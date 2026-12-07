-module(std_evidence_bridge).
-export([find_evidence/2, insert_canonical/2, insert_static/3,
         select_evidence/2, reframe_evidence/3,
         append_tail/3,
         lift_evidence/2, lift_all_evidence/2, lift_for/3, install_handler/3, bind/2, mbind/3, reroot/4, run/1,
         abort/3, resume_into/4, fin_resume/4, process_thunk/1, apply_op/2, entry/3]).

%% Evidence vector layout: a tuple of {EffectTag, OpTuple} entries sorted
%% canonically (alphabetically) by EffectTag. Within each OpTuple, op
%% closures are sorted alphabetically by op name. The outer tuple is
%% typically <= 5 entries, so linear walks are fine.

%% Look up the OpTuple for a given effect tag. Used on open-row paths;
%% closed-row sites are expected to compute the index statically and use
%% erlang:element/2 directly.
find_evidence(Evidence, Tag) ->
    case find_evidence_at(Evidence, Tag, 1, tuple_size(Evidence)) of
        {ok, OpTuple} -> OpTuple;
        not_found -> erlang:error({evidence_tag_not_found, Tag})
    end.

find_evidence_at(_Evidence, _Tag, I, N) when I > N -> not_found;
find_evidence_at(Evidence, Tag, I, N) ->
    case element(I, Evidence) of
        Entry when element(1, Entry) =:= Tag -> {ok, element(2, Entry)};
        _ -> find_evidence_at(Evidence, Tag, I + 1, N)
    end.

%% Insert a new {Tag, OpTuple} entry at its canonical position. If an entry
%% with the same tag already exists, replace it (innermost-wins semantics
%% for nested `with` blocks).
insert_canonical(Evidence, NewEntry) ->
    NewTag = element(1, NewEntry),
    insert_at(tuple_to_list(Evidence), NewTag, NewEntry, []).

insert_at([], _NewTag, NewEntry, Acc) ->
    list_to_tuple(lists:reverse([NewEntry | Acc]));
insert_at([Old | Rest], NewTag, NewEntry, Acc) when element(1, Old) =:= NewTag ->
    list_to_tuple(lists:reverse([NewEntry | Acc]) ++ Rest);
insert_at([Old | Rest], NewTag, NewEntry, Acc) when element(1, Old) < NewTag ->
    insert_at(Rest, NewTag, NewEntry, [Old | Acc]);
insert_at([Old | Rest], NewTag, NewEntry, Acc) when element(1, Old) > NewTag ->
    list_to_tuple(lists:reverse([NewEntry | Acc]) ++ [Old | Rest]).

%% Install a handler into an open evidence frame. Only the known positional
%% prefix is canonicalized; globally sorting would move static slots behind
%% unknown tail entries. An exact entry is removed from either part before the
%% replacement is inserted into the prefix.
insert_static(Evidence, StaticCount, NewEntry) ->
    NewTag = element(1, NewEntry),
    Entries = tuple_to_list(Evidence),
    {Prefix, Tail} = lists:split(StaticCount, Entries),
    CleanPrefix = [Entry || Entry <- Prefix, element(1, Entry) =/= NewTag],
    CleanTail = [Entry || Entry <- Tail, element(1, Entry) =/= NewTag],
    NewPrefix = tuple_to_list(insert_at(CleanPrefix, NewTag, NewEntry, [])),
    list_to_tuple(NewPrefix ++ CleanTail).

%% Build a closed callee frame from positional/tag selectors. Unlike
%% reframe_evidence/3, this deliberately drops every unselected entry. It is
%% used when a closed CPS function value is adapted to an open callback slot:
%% the surrounding HOF's tail belongs to the adapter ABI, not to the closed
%% function it invokes.
select_evidence(Evidence, Selectors) ->
    list_to_tuple([element(selector_position(Evidence, Selector), Evidence)
                   || Selector <- Selectors]).

%% Build a callee-shaped open-row vector. Selectors identify the callee's
%% positional static prefix: integers address the caller's own static prefix,
%% while atoms select an entry by its tag from the forwarded remainder.
%% FramePlan names the source prefix length and the source-static positions
%% that instantiate the target row variable. The already-tagged source tail is
%% always forwarded; omitted declaration-prefix slots are not implicitly
%% leaked into it.
reframe_evidence(Evidence, {StaticCount, ForwardStaticPositions}, Selectors) ->
    Positions = [selector_position(Evidence, S) || S <- Selectors],
    SelectedPositions = unique_positions(Positions),
    Selected = [element(I, Evidence) || I <- Positions],
    ForwardPositions = unique_positions(
        ForwardStaticPositions ++ lists:seq(StaticCount + 1, tuple_size(Evidence))),
    Remaining = [element(I, Evidence)
                 || I <- ForwardPositions,
                    not lists:member(I, SelectedPositions)],
    list_to_tuple(Selected ++ Remaining).

%% An effect-operation callback with an open row receives its named effects
%% from the handler that invokes it, while the unknown row tail comes from the
%% original perform site. Take the entries for NamedTags from the call-time
%% frame and every other entry from the captured perform-site frame. Nothing
%% else in the call-time frame is kept: a handler of an effect in `..r` that
%% happens to surround the handler arm must not shadow the perform site's.
%% A named effect the call-time frame lacks (one provided natively, such as
%% `Actor` under `spawn`) falls back to the captured entry if there is one.
%% The result is only ever read by tag.
append_tail(CallEvidence, CapturedEvidence, NamedTags) ->
    Named = [Entry || Entry <- tuple_to_list(CallEvidence),
                      lists:member(element(1, Entry), NamedTags)],
    Supplied = [element(1, Entry) || Entry <- Named],
    Tail = [Entry || Entry <- tuple_to_list(CapturedEvidence),
                     not lists:member(element(1, Entry), Supplied)],
    list_to_tuple(Named ++ Tail).

unique_positions(Positions) -> unique_positions(Positions, []).

unique_positions([], Acc) -> lists:reverse(Acc);
unique_positions([Position | Rest], Acc) ->
    case lists:member(Position, Acc) of
        true -> unique_positions(Rest, Acc);
        false -> unique_positions(Rest, [Position | Acc])
    end.

selector_position(Evidence, I) when is_integer(I), I >= 1,
                                      I =< tuple_size(Evidence) -> I;
selector_position(Evidence, Tag) when is_atom(Tag) ->
    case entry_position(Evidence, Tag, 1, tuple_size(Evidence)) of
        {ok, Position} -> Position;
        not_found -> erlang:error({evidence_tag_not_found, Tag})
    end.

entry_position(_Evidence, _Tag, I, N) when I > N -> not_found;
entry_position(Evidence, Tag, I, N) ->
    case element(I, Evidence) of
        Entry when element(1, Entry) =:= Tag -> {ok, I};
        _ -> entry_position(Evidence, Tag, I + 1, N)
    end.


%% ---------------------------------------------------------------------------
%% The continuation of a `with` (see docs/effect-implementation.md).
%%
%% Inside a `with`, CPS code returns a plain value or a suspension
%% {'$saga_meta', M}: an operation handled further out was performed, and M
%% takes the meta continuation Mk, everything that happens once the handled
%% computation has a value. Mk is the continuation of the `with` (a fun), or
%% {mk, Frames, Last, Keys}: the frames to run in order, then Last.
%%
%%   {k, Ref, F}   the code after a `resume' in an arm of the `with' Ref
%%   {fin, Key}    the end of a `finally' region (its cleanup is stored under
%%                 Key in the process dictionary until it has run)
%%   {held, Keys}  regions that a suspension carried out of themselves
%%
%% Last is the continuation of the `with' (a fun), `run' at a `run' site, or
%% {reroot, Ref, Frame, F} at a `resume' that delimits the computation of the
%% `with' Ref again in the frame Frame. Keys are the keys of the regions in
%% Frames, innermost first. Frames are only ever added at the front, so Last
%% and Keys are kept up to date as they are (`push/2') and never computed
%% by walking the frames: a loop that adds a frame at every step stays
%% linear.
%%
%% An arm that does not resume aborts: it throws {'$saga_abort', Ref, Tag, V},
%% caught where the `with' Ref delimits the computation: at its entry, at
%% every resumption of it through its lifted frame, after a non-tail
%% `resume' in its arms, and around the code after such a `resume'.

%% The frame a `with` inherits, with every operation suspending instead of
%% calling its handler. Tags and positions are unchanged. This is the only
%% function that knows the frame's representation.
%%
%% An entry {Tag, Ops} is *direct*: every arm of its handler resumes at most
%% once and only in tail position, has no `finally', and performs nothing
%% but operations of direct entries (`entry/3'). Such an arm, run where the
%% operation is performed, leaves no frame and returns no suspension, so it
%% needs no lifting. An entry {Tag, Ops, lift} (any other handler, and every
%% lifted entry) is lifted.
lift_evidence(Evidence, Ref) ->
    case all_direct(Evidence) of
        true -> Evidence;
        false ->
            list_to_tuple([lift_entry(Entry, Ref) || Entry <- tuple_to_list(Evidence)])
    end.

%% The frame of a `with' whose arms may resume in another frame (a `resume'
%% in a function inside an arm, or under a `with' inside it): every entry is
%% lifted, direct ones too. The resumed computation must reach the handlers
%% around its `resume' (`reroot/4'); a direct entry would instead be called
%% where the operation is performed, from the frame it was captured with.
lift_all_evidence(Evidence, Ref) ->
    list_to_tuple([lift_entry(Entry, Ref, all) || Entry <- tuple_to_list(Evidence)]).

%% The lifting for a `with' of a handler value: one whose arms resume in
%% another frame is {reroot, Fun}.
lift_for(Evidence, Ref, {reroot, _}) -> lift_all_evidence(Evidence, Ref);
lift_for(Evidence, Ref, _Value) -> lift_evidence(Evidence, Ref).

%% The tuple of operations (and return clause) of a handler value installed
%% by the `with' Ref, whose lifted frame, Frame, its arms perform in.
install_handler({reroot, Fun}, Ref, Frame) -> Fun(Ref, Frame);
install_handler(Fun, Ref, Frame) -> Fun(Ref, Frame).

%% Whether every entry of a frame is direct. Frames are small; the common
%% sizes are checked in one clause.
all_direct({}) -> true;
all_direct({{_, _}}) -> true;
all_direct({{_, _}, {_, _}}) -> true;
all_direct({{_, _}, {_, _}, {_, _}}) -> true;
all_direct({{_, _}, {_, _}, {_, _}, {_, _}}) -> true;
all_direct(Evidence) when tuple_size(Evidence) =< 4 -> false;
all_direct(Evidence) -> all_direct(Evidence, tuple_size(Evidence)).

all_direct(_Evidence, 0) -> true;
all_direct(Evidence, I) ->
    tuple_size(element(I, Evidence)) =:= 2 andalso all_direct(Evidence, I - 1).

%% The entry of a handler whose arms have the shape of a direct one but
%% perform operations, through Frame: direct when every entry of Frame is,
%% since then none of those operations can suspend.
entry(Tag, Ops, Frame) ->
    case all_direct(Frame) of
        true -> {Tag, Ops};
        false -> {Tag, Ops, lift}
    end.

lift_entry({_, _, lift} = Entry, Ref) -> lift_entry(Entry, Ref, all);
lift_entry(Entry, _Ref) -> Entry.

lift_entry({Tag, Ops}, Ref, all) -> lift_entry({Tag, Ops, lift}, Ref, all);
lift_entry({Tag, Ops, lift}, Ref, all) ->
    {Tag, list_to_tuple([lift_op(element(I, Ops), Ref, Tag, I)
                         || I <- lists:seq(1, tuple_size(Ops))]), lift}.

%% An operation closure takes its arguments and then the continuation. Once
%% the meta continuation is known, the handler gets a continuation that runs
%% the rest of the handled computation, delimited again by the `with', and
%% then the meta continuation. Tag and I name the operation, for a meta
%% continuation that sends it to another frame (`reroot/4'). An operation of
%% more arguments than the clauses below cover is lifted into a tuple, which
%% the code performing it calls through `apply_op/2'.
lift_op(Op, Ref, T, I) when is_function(Op, 1) -> fun(K) -> lifted(Op, [], K, Ref, T, I) end;
lift_op(Op, Ref, T, I) when is_function(Op, 2) ->
    fun(A, K) -> lifted(Op, [A], K, Ref, T, I) end;
lift_op(Op, Ref, T, I) when is_function(Op, 3) ->
    fun(A, B, K) -> lifted(Op, [A, B], K, Ref, T, I) end;
lift_op(Op, Ref, T, I) when is_function(Op, 4) ->
    fun(A, B, C, K) -> lifted(Op, [A, B, C], K, Ref, T, I) end;
lift_op(Op, Ref, T, I) when is_function(Op, 5) ->
    fun(A, B, C, D, K) -> lifted(Op, [A, B, C, D], K, Ref, T, I) end;
lift_op(Op, Ref, T, I) when is_function(Op, 6) ->
    fun(A, B, C, D, E, K) -> lifted(Op, [A, B, C, D, E], K, Ref, T, I) end;
lift_op(Op, Ref, T, I) when is_function(Op, 7) ->
    fun(A, B, C, D, E, F, K) -> lifted(Op, [A, B, C, D, E, F], K, Ref, T, I) end;
lift_op(Op, Ref, T, I) when is_function(Op, 8) ->
    fun(A, B, C, D, E, F, G, K) -> lifted(Op, [A, B, C, D, E, F, G], K, Ref, T, I) end;
lift_op(Op, Ref, T, I) -> {'$saga_lifted', Op, Ref, T, I}.

%% Call an operation closure with its arguments, the continuation last. The
%% code performing an operation of more than seven arguments calls it here,
%% since its lifted form is a tuple (`lift_op/4').
apply_op({'$saga_lifted', Op, Ref, T, I}, ArgsAndK) ->
    {Args, [K]} = lists:split(length(ArgsAndK) - 1, ArgsAndK),
    lifted(Op, Args, K, Ref, T, I);
apply_op(Op, ArgsAndK) -> erlang:apply(Op, ArgsAndK).

%% An operation suspends to its handler. One given a callback is no
%% exception: the arm calls the callback where it runs, with its own frame.
%% A handler taken from the frame a computation was resumed in (`reroot/4')
%% runs in that computation's extent (`rerooted/3'), so that a native one
%% passes the binding on: the function `spawn' starts runs under the
%% handlers the computation runs under.
lifted(Op, Args, K, Ref, Tag, I) ->
    {'$saga_meta',
     fun(Mk) ->
             Handler = handler_for(Op, Ref, Tag, I, Mk),
             Call = fun() ->
                            apply_op(Handler,
                                     Args ++ [fun(V) -> resume_into(Ref, K, V, Mk) end])
                    end,
             case Mk of
                 {mk, _, {reroot, _, _, _} = Last, _} -> in_extent(Last, Call);
                 _ -> Call()
             end
     end}.

%% The handler a suspension goes to: the one in the frame the `with' lifted,
%% unless its meta continuation ends at a `resume' that delimits the
%% computation again in another frame (`reroot/4'): then the one in that
%% frame. At a `run' site, the handler the computation currently runs under.
handler_for(Op, _Ref, _Tag, _I, Mk) when is_function(Mk) -> Op;
handler_for(_Op, _Ref, Tag, I, {mk, _, {reroot, _, Frame, _}, _}) ->
    element(I, find_evidence(Frame, Tag));
handler_for(Op, Ref, Tag, I, {mk, _, run, _}) -> current_handler(Op, Ref, Tag, I);
handler_for(Op, _Ref, _Tag, _I, _Mk) -> Op.

%% While a computation of the `with' Ref that was resumed in another frame
%% runs (`rerooted/3'), an operation it performs in place, or at a `run'
%% site, goes to the handler in that frame.
current_handler(Op, Ref, Tag, I) ->
    case get('$saga_reroots') of
        #{Ref := Frame} -> element(I, find_evidence(Frame, Tag));
        _ -> Op
    end.

%% Run Fun as part of the computation of the `with' Ref, resumed in the frame
%% Frame. The binding is kept in the process dictionary, as a map from the
%% `with' to its frame, for the extent of Fun only: what Fun leaves
%% suspended is resumed later through `resume_into/4', which runs it again.
rerooted(Ref, Frame, Fun) ->
    Old = get('$saga_reroots'),
    Map = case Old of
              undefined -> #{};
              _ -> Old
          end,
    put('$saga_reroots', Map#{Ref => Frame}),
    try Fun()
    after
        case Old of
            undefined -> erase('$saga_reroots');
            _ -> put('$saga_reroots', Old)
        end
    end.

%% Fun as part of the computation of the `with' whose meta continuation ends
%% in Last.
in_extent({reroot, Ref, Frame, _}, Fun) -> rerooted(Ref, Frame, Fun);
in_extent(_Last, Fun) -> Fun().

%% The abort of an arm of the `with' Ref, from effect Tag. It is control
%% flow, not an error, and is raised without a stack trace: taking one costs
%% time in proportion to the depth of the stack, which grows with every
%% `resume' whose value is used, so a loop of such resumes whose arms then
%% abort was quadratic.
abort(Ref, Tag, Value) -> erlang:raise(throw, {'$saga_abort', Ref, Tag, Value}, []).

%% Resume a computation suspended inside the `with' Ref: its aborts are
%% caught here again, and an exception leaving it runs the cleanups of the
%% `finally' regions it is inside of. A computation inside regions can only
%% be resumed by the process that entered them (`check_owner/1').
resume_into(Ref, K, V, Mk) when is_function(Mk) ->
    R = try K(V)
        catch throw:{'$saga_abort', Ref, _, A} -> A
        end,
    bind(R, Mk);
resume_into(Ref, K, V, {mk, _, Last, Keys} = Mk) ->
    check_owner(Keys),
    R = case {Last =/= run, Keys} of
            {false, []} -> in_extent(Last, fun() -> K(V) end);
            {Owns, _} ->
                try in_extent(Last, fun() -> K(V) end)
                catch
                    throw:{'$saga_abort', Ref, _, A} when Owns ->
                        cleanup(held(Mk)),
                        A;
                    C:E:S ->
                        cleanup(Keys),
                        erlang:raise(C, E, S)
                end
        end,
    bind(R, Mk).

%% The value of a handled computation goes to the continuation of its `with`.
%% A suspension passing out of `finally' regions takes them along: they are
%% held by whatever handles it, and cleaned up if that handler aborts.
bind({'$saga_meta', M}, Mk) when is_function(Mk) -> M(Mk);
bind({'$saga_meta', M}, {mk, _, _, Keys} = Mk) -> guard(Keys, fun() -> M(Mk) end);
bind(Value, Mk) when is_function(Mk) -> Mk(Value);
bind(Value, {mk, [], Last, _}) -> finish(Value, Last);
bind(Value, {mk, [{k, Ref, F} | Rest], Last, Keys}) ->
    R = case {Ref =/= none andalso Last =/= run, Keys} of
            {false, []} -> in_extent(Last, fun() -> F(Value) end);
            {Owns, _} ->
                try in_extent(Last, fun() -> F(Value) end)
                catch
                    throw:{'$saga_abort', Ref, _, A} when Owns -> A;
                    C:E:S -> cleanup(Keys), erlang:raise(C, E, S)
                end
        end,
    bind(R, {mk, Rest, Last, Keys});
bind(Value, {mk, [{fin, Key} | Rest], Last, [Key | Keys]}) ->
    in_extent(Last, fun() -> fin_exit(Key) end),
    bind(Value, {mk, Rest, Last, Keys});
bind(Value, {mk, [{held, Held} | Rest], Last, Keys}) ->
    bind(Value, {mk, Rest, Last, lists:nthtail(length(Held), Keys)}).

finish(Value, run) -> Value;
finish(Value, {reroot, _, _, F}) -> F(Value);
finish(Value, K) -> K(Value).

%% Mk with Frame in front.
push(Frame, Mk) when is_function(Mk) -> push(Frame, {mk, [], Mk, []});
push({fin, Key} = Frame, {mk, Frames, Last, Keys}) -> {mk, [Frame | Frames], Last, [Key | Keys]};
push({held, Held} = Frame, {mk, Frames, Last, Keys}) ->
    {mk, [Frame | Frames], Last, Held ++ Keys};
push(Frame, {mk, Frames, Last, Keys}) -> {mk, [Frame | Frames], Last, Keys}.

%% `let r = resume x; F(r)' in an arm of the `with' Ref: F runs on the value
%% of the handled computation, before the continuation of the `with'.
mbind({'$saga_meta', M}, F, Ref) ->
    {'$saga_meta', fun(Mk) -> M(push({k, Ref, F}, Mk)) end};
mbind(Value, F, _Ref) -> F(Value).

%% `let r = resume x; F(r)' where the frame at the `resume' is not the one
%% the arm's `with' Ref lifted: in a function inside the arm (which may be
%% called anywhere, also after the `with' has returned) or under a `with'
%% inside the arm. Resume runs the computation (its own aborts caught). The
%% computation is delimited here again, as if its `with' were installed at
%% the `resume': an operation it performs that the `with' does not handle
%% goes to the handler for it in Frame, with F, and then whatever that
%% handler captures, as its continuation.
reroot(Ref, Frame, Resume, F) ->
    case rerooted(Ref, Frame, Resume) of
        {'$saga_meta', _} = S -> bind(S, {mk, [], {reroot, Ref, Frame, F}, []});
        Value -> F(Value)
    end.

%% `resume' in an arm with a `finally' block, Cleanup: the resumed
%% computation is a region. Cleanup runs once, when the region ends: with a
%% value, with an exception (a panic, or the abort of a `with' further out),
%% or when the handler holding it after a suspension aborts. The key records
%% the process that entered the region, which is the only one that can end it
%% (`check_owner/1').
fin_resume(Ref, Cleanup, K, V) ->
    Key = {self(), make_ref()},
    put(Key, Cleanup),
    R = try K(V)
        catch
            throw:{'$saga_abort', Ref, _, A} -> A;
            C:E:S -> fin_exit(Key), erlang:raise(C, E, S)
        end,
    case R of
        {'$saga_meta', M} ->
            {'$saga_meta', fun(Mk) -> guard([Key], fun() -> M(push({fin, Key}, Mk)) end) end};
        _ -> fin_exit(Key), R
    end.

%% Hand a suspension that left the regions Keys to its handler. While the
%% handler runs, an exception ends the regions; if it suspends in turn, the
%% regions go along with that suspension, held by whatever handles it.
guard([], Thunk) -> Thunk();
guard(Keys, Thunk) ->
    R = try Thunk()
        catch C:E:S -> cleanup(Keys), erlang:raise(C, E, S)
        end,
    case R of
        {'$saga_meta', M} ->
            {'$saga_meta', fun(Mk) -> guard(Keys, fun() -> M(push({held, Keys}, Mk)) end) end};
        _ -> R
    end.

fin_exit(Key) ->
    case erase(Key) of
        undefined -> ok;
        Cleanup -> _ = Cleanup(), ok
    end.

cleanup(Keys) -> lists:foreach(fun fin_exit/1, Keys).

%% A computation inside `finally' regions resumed by another process than the
%% one that entered them: their cleanups are in that process's dictionary,
%% and it alone can run them, so the computation cannot go on here. All the
%% regions of one meta continuation were entered by one process (a
%% computation that moved with a region open never got further), so the
%% innermost one decides.
check_owner([{Owner, _} | _]) when Owner =/= self() ->
    erlang:error({saga_error, panic,
                  <<"a computation inside a `finally` block was resumed in another process: "
                    "the block can only be cleaned up by the process that entered it">>,
                  <<>>, <<>>, <<>>, 0});
check_owner(_Keys) -> ok.

%% The regions held by suspensions, in the frames of Mk. Only read when a
%% `with' catches its own abort in a resumption.
held({mk, Frames, _, _}) -> lists:append([Keys || {held, Keys} <- Frames]).

%% `bind' where the caller is not CPS code and needs a plain value. A `run'
%% site does not delimit any `with': an abort passes through it to the `with'
%% it belongs to.
run({'$saga_meta', M}) -> run(M({mk, [], run, []}));
run(Value) -> Value.

%% The computation of a spawned process, made in the spawning process: it
%% runs under the handlers the spawning process's computations run under
%% (`rerooted/3'). An abort of a `with' in the process that spawned it cannot
%% be delivered there.
process_thunk(Thunk) ->
    Reroots = get('$saga_reroots'),
    fun() ->
            case Reroots of
                undefined -> ok;
                _ -> put('$saga_reroots', Reroots)
            end,
            run_process(Thunk)
    end.

run_process(Thunk) ->
    try run(Thunk())
    catch
        throw:{'$saga_abort', _, Tag, _} ->
            Msg = unicode:characters_to_binary(
                    io_lib:format("the handler of effect ~ts aborted in a process spawned "
                                  "inside its `with`: an abort cannot cross a process boundary",
                                  [Tag])),
            erlang:error({saga_error, panic, Msg, <<>>, <<>>, <<>>, 0})
    end.
