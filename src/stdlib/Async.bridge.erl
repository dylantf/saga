-module(std_async_bridge).
-export([start/1, wait/1]).

%% A future is `{Ref, Monitor}'. The task's result, or how it failed, comes
%% back tagged with `Ref'. Each `wait' receives only its own future's
%% message, so futures of different types share the caller's mailbox without
%% one being taken for another.
%%
%% A task that fails makes `wait' panic, so the failure shows up where the
%% caller waits for the result (and `catch_panic' can recover it) instead of
%% the caller waiting forever. The task catches its own failure and sends it
%% back; the monitor covers a task killed from outside before it replied.
%% Its messages carry their own tag, so a `receive' matching `Down' never
%% sees them.
start(F) ->
    Caller = self(),
    Ref = make_ref(),
    {_Pid, Monitor} = spawn_opt(
        fun() ->
            Reply =
                try F(unit) of
                    Value -> {ok, Value}
                catch
                    Class:Reason -> {failed, Class, Reason}
                end,
            Caller ! {'$saga_future', Ref, Reply}
        end,
        [{monitor, [{tag, '$saga_future_down'}]}]
    ),
    {Ref, Monitor}.

wait({Ref, Monitor}) ->
    receive
        {'$saga_future', Ref, {ok, Value}} ->
            erlang:demonitor(Monitor, [flush]),
            Value;
        {'$saga_future', Ref, {failed, Class, Reason}} ->
            erlang:demonitor(Monitor, [flush]),
            failed(Class, Reason);
        {'$saga_future_down', Monitor, process, _Pid, Reason} ->
            failed(exit, Reason)
    end.

failed(error, {saga_error, Kind, Msg, Module, Function, File, Line}) ->
    erlang:error({saga_error, Kind, prefixed(Msg), Module, Function, File, Line});
failed(exit, Reason) ->
    Text = io_lib:format("its process exited: ~0tp", [Reason]),
    panic(unicode:characters_to_binary(Text));
failed(Class, Reason) ->
    panic(saga_runtime:format_caught_panic(Class, Reason)).

panic(Text) ->
    erlang:error({saga_error, panic, prefixed(Text), <<>>, <<>>, <<>>, 0}).

prefixed(Msg) ->
    <<"async task failed: ", Msg/binary>>.
