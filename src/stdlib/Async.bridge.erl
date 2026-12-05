-module(std_async_bridge).
-export([start/1, wait/1]).

%% A future is the reference its result is sent back under. Each `wait'
%% receives only the message for its own future, so futures of different
%% types share the caller's mailbox without one being taken for another.
start(F) ->
    Caller = self(),
    Ref = make_ref(),
    spawn(fun() -> Caller ! {'$saga_future', Ref, F(unit)} end),
    Ref.

wait(Ref) ->
    receive
        {'$saga_future', Ref, Value} -> Value
    end.
