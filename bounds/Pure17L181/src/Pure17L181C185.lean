import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step75898 : Forces 17 181 15 [1,3,0,12,0,0,9,0,10,0,7,0,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41caa6394834618830c2),(4,p 0x861418b3662925cb41caa2394834618830c2),(12,p 0x861398b3662925ca41c9a2394834518828c2),(8,p 0x85b318b325a9254941c89e294824418820c2),(4,p 0x1b64c62cb94a49121071e314a1c318818c2),(2,p 0x6cc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step75899 : Forces 17 181 15 [1,3,14,12,0,0,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630529421081a294a)] ?_
  decide +kernel

theorem step75900 : Forces 17 181 15 [1,3,0,12,14,0,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 9997 [(133,p 0x430a0c59931492e5a0e4c8314398834618830c2),(734,p 0x4309cc59931492e520e4c831439882c518828c2),(66,p 0x4309cc59931492e520e4c731439882c518828c2),(200,p 0x1d64c62cb96a49321071e318a24418820c2),(667,p 0xa528318c)] ?_
  decide +kernel

theorem step95375 : Forces 17 181 16 [1,3,0,12,0,14,9,0,10,0,7,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step95376 : Forces 17 181 16 [1,3,15,12,0,14,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 10001 [(357,p 0x2185062cd98a49729071283111ca40c51862883142),(1072,p 0x216cc62cb96a49321071a2948),(2142,p 0x318c14a508420294a)] ?_
  decide +kernel

theorem step120191 : Forces 17 181 17 [1,3,0,12,15,14,9,0,10,0,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step120192 : Forces 17 181 17 [1,3,16,12,15,14,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c5972d49264a0e)] ?_
  decide +kernel

theorem step120193 : Forces 17 181 17 [1,3,0,12,15,14,9,16,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 10004 [(667,p 0x430a0c59b314918a40b51c528c34618830c2),(333,p 0x859318b2e5a9224418820c2)] ?_
  decide +kernel

theorem step120194 : Forces 17 181 17 [1,3,0,12,15,14,9,0,10,16,7,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step120195 : Forces 17 181 17 [1,3,0,12,15,14,9,0,10,0,7,16,0,5,6,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step120196 : Forces 17 181 17 [1,3,0,12,15,14,9,0,10,0,7,0,16,5,6,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step95377 : Forces 17 181 16 [1,3,0,12,15,14,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120193⟩, True.intro⟩, step120194⟩, True.intro⟩, step120195⟩, step120196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95378 : Forces 17 181 16 [1,3,0,12,0,14,9,15,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 9999 [(833,p 0x10c2731664c5245a902d472239482c518828c2),(417,p 0x42c98c5972d491e294824418820c2)] ?_
  decide +kernel

theorem step120197 : Forces 17 181 17 [1,3,0,12,0,14,9,0,10,15,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step120198 : Forces 17 181 17 [1,3,16,12,0,14,9,0,10,15,7,0,0,5,6,2] [] Required := by
  refine collision 0 4 8 11 32 ?_
  decide +kernel

theorem step150411 : Forces 17 181 18 [1,3,0,12,16,14,9,0,10,15,7,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step150412 : Forces 17 181 18 [1,3,17,12,16,14,9,0,10,15,7,0,0,5,6,2] [] Required := by
  refine collision 1 4 8 11 32 ?_
  decide +kernel

theorem step150413 : Forces 17 181 18 [1,3,0,12,16,14,9,17,10,15,7,0,0,5,6,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step150414 : Forces 17 181 18 [1,3,0,12,16,14,9,0,10,15,7,17,0,5,6,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step150415 : Forces 17 181 18 [1,3,0,12,16,14,9,0,10,15,7,0,17,5,6,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step120199 : Forces 17 181 17 [1,3,0,12,16,14,9,0,10,15,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step150411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150414⟩, step150415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120200 : Forces 17 181 17 [1,3,0,12,0,14,9,16,10,15,7,0,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step120201 : Forces 17 181 17 [1,3,0,12,0,14,9,0,10,15,7,16,0,5,6,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step120202 : Forces 17 181 17 [1,3,0,12,0,14,9,0,10,15,7,0,16,5,6,2] [] Required := by
  refine priced 10004 [(556,p 0x85062c631431892e520e25061e39482c518828c2),(833,p 0x366316318a2a4a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step95379 : Forces 17 181 16 [1,3,0,12,0,14,9,0,10,15,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120198⟩, True.intro⟩, step120199⟩, True.intro⟩, True.intro⟩, step120200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120201⟩, step120202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120203 : Forces 17 181 17 [1,3,0,12,0,14,9,0,10,0,7,15,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step120204 : Forces 17 181 17 [1,3,16,12,0,14,9,0,10,0,7,15,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a497290712830f1ca40a51852882942),(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step150416 : Forces 17 181 18 [1,3,0,12,16,14,9,0,10,0,7,15,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step150417 : Forces 17 181 18 [1,3,17,12,16,14,9,0,10,0,7,15,0,5,6,2] [] Required := by
  refine priced 9997 [(833,p 0x8506b0835664c524b948389418420a),(1667,p 0xa5284210)] ?_
  decide +kernel

theorem step150418 : Forces 17 181 18 [1,3,0,12,16,14,9,17,10,0,7,15,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a48b520528e2c518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step150419 : Forces 17 181 18 [1,3,0,12,16,14,9,0,10,17,7,15,0,5,6,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step150420 : Forces 17 181 18 [1,3,0,12,16,14,9,0,10,0,7,15,17,5,6,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step120205 : Forces 17 181 17 [1,3,0,12,16,14,9,0,10,0,7,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step150416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150418⟩, True.intro⟩, step150419⟩, True.intro⟩, True.intro⟩, step150420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120206 : Forces 17 181 17 [1,3,0,12,0,14,9,16,10,0,7,15,0,5,6,2] [] Required := by
  refine priced 9998 [(556,p 0x8506b0835664c5245a902d472239482c518828c2),(277,p 0x8506b0735664c5245a9029472239482c518828c2),(278,p 0x1cd6972d491a294824418820c2),(833,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step120207 : Forces 17 181 17 [1,3,0,12,0,14,9,0,10,16,7,15,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step120208 : Forces 17 181 17 [1,3,0,12,0,14,9,0,10,0,7,15,16,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step95380 : Forces 17 181 16 [1,3,0,12,0,14,9,0,10,0,7,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step120203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120204⟩, True.intro⟩, step120205⟩, True.intro⟩, True.intro⟩, step120206⟩, True.intro⟩, step120207⟩, True.intro⟩, True.intro⟩, step120208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95381 : Forces 17 181 16 [1,3,0,12,0,14,9,0,10,0,7,0,15,5,6,2] [] Required := by
  refine priced 10001 [(625,p 0x10a0c59931492e520e25062239482c518828c2),(208,p 0xe98c5972d492a4a0e21061e314824418820c2),(625,p 0x64c62cb96a49321071a294824318818c2),(209,p 0x64c62cb96a49321071a29481c318818c2)] ?_
  decide +kernel

theorem step75901 : Forces 17 181 15 [1,3,0,12,0,14,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step95375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95376⟩, True.intro⟩, step95377⟩, True.intro⟩, True.intro⟩, step95378⟩, True.intro⟩, step95379⟩, True.intro⟩, step95380⟩, step95381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75902 : Forces 17 181 15 [1,3,0,12,0,0,9,14,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 33 [(1,p 0x4309ec599314916a40b51c9a239482c518828c2),(1,p 0x4309cc599314916a40b51c9a239482c518828c2),(1,p 0x4309cc599314916a40a51c9a239482c518828c2),(1,p 0xeb263165cb52479a294824418820c2)] ?_
  decide +kernel

theorem step95382 : Forces 17 181 16 [1,3,0,12,0,0,9,0,10,14,7,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step95383 : Forces 17 181 16 [1,3,15,12,0,0,9,0,10,14,7,0,0,5,6,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step95384 : Forces 17 181 16 [1,3,0,12,15,0,9,0,10,14,7,0,0,5,6,2] [] Required := by
  refine priced 84 [(3,p 0x2184e62c631431892e5a0e4c831439882c518828c2),(5,p 0x2184e62c631431892e520e4c731439882c518828c2),(2,p 0x3ac98c59321071e318a24418820c2)] ?_
  decide +kernel

theorem step95385 : Forces 17 181 16 [1,3,0,12,0,15,9,0,10,14,7,0,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step95386 : Forces 17 181 16 [1,3,0,12,0,0,9,15,10,14,7,0,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step95387 : Forces 17 181 16 [1,3,0,12,0,0,9,0,10,14,7,15,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x8506b073565ca41c99e39482c518828c2),(1,p 0x421034529418c6)] ?_
  decide +kernel

theorem step95388 : Forces 17 181 16 [1,3,0,12,0,0,9,0,10,14,7,0,15,5,6,2] [] Required := by
  refine priced 10002 [(476,p 0x10a0c58d62863125ca41c99e39482c518828c2),(953,p 0x6cc62c631454941c89e294824418820c2)] ?_
  decide +kernel

theorem step75903 : Forces 17 181 15 [1,3,0,12,0,0,9,0,10,14,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step95382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95383⟩, True.intro⟩, step95384⟩, step95385⟩, True.intro⟩, step95386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95387⟩, step95388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75904 : Forces 17 181 15 [1,3,0,12,0,0,9,0,10,0,7,14,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab3262925ca41c99e39482c518828c2),(1,p 0xa528421034529418c6)] ?_
  decide +kernel

theorem step75905 : Forces 17 181 15 [1,3,0,12,0,0,9,0,10,0,7,0,14,5,6,2] [] Required := by
  refine priced 16 [(1,p 0x21418b3262925ca41c9a2394834518828c2),(1,p 0x1b318b325a9254941c89e294824418820c2)] ?_
  decide +kernel

theorem step58631 : Forces 17 181 14 [1,3,0,12,0,0,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step75898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75899⟩, True.intro⟩, step75900⟩, step75901⟩, True.intro⟩, step75902⟩, True.intro⟩, step75903⟩, True.intro⟩, step75904⟩, step75905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35363 : Forces 17 181 13 [1,3,0,12,0,0,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58631
  decide +kernel

theorem step75906 : Forces 17 181 15 [1,3,0,0,12,0,9,0,10,0,7,0,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step75907 : Forces 17 181 15 [1,3,14,0,12,0,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step95389 : Forces 17 181 16 [1,3,0,14,12,0,9,0,10,0,7,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e549314398834618830c2),(4,p 0x430a0c59b31492e5a0e548314398834618830c2),(12,p 0x4309cc59b31492e520e4c8314398834518828c2),(8,p 0x216cc62cc96a495250722398a24418820c2),(4,p 0x1b64c62cb94a49121071e318a1c318818c2),(2,p 0x1b318c14a508420318c1c318818c2)] ?_
  decide +kernel

theorem step95390 : Forces 17 181 16 [1,3,15,14,12,0,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 10003 [(286,p 0x4309cc59931492a4a0e4473143988),(285,p 0x42e9ac5992d492a4a0e4473143188),(858,p 0x42e98c5992d492a4a0e4473143188),(1142,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step120209 : Forces 17 181 17 [1,3,0,14,12,15,9,0,10,0,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step120210 : Forces 17 181 17 [1,3,16,14,12,15,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c5972d49264a0e)] ?_
  decide +kernel

theorem step120211 : Forces 17 181 17 [1,3,0,14,12,15,9,16,10,0,7,0,0,5,6,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step120212 : Forces 17 181 17 [1,3,0,14,12,15,9,0,10,16,7,0,0,5,6,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step120213 : Forces 17 181 17 [1,3,0,14,12,15,9,0,10,0,7,16,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0735664c524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step120214 : Forces 17 181 17 [1,3,0,14,12,15,9,0,10,0,7,0,16,5,6,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step95391 : Forces 17 181 16 [1,3,0,14,12,15,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120211⟩, True.intro⟩, step120212⟩, True.intro⟩, step120213⟩, step120214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95392 : Forces 17 181 16 [1,3,0,14,12,0,9,15,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 10001 [(909,p 0x2184e62cc98a48b520528e4c831439882c518828c2),(455,p 0x3ac98c59729491e318a24318818c2)] ?_
  decide +kernel

theorem step120215 : Forces 17 181 17 [1,3,0,14,12,0,9,0,10,15,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step120216 : Forces 17 181 17 [1,3,16,14,12,0,9,0,10,15,7,0,0,5,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x10ba6b16318a2a4a0e4473143188),(1428,p 0x18c608420318c)] ?_
  decide +kernel

theorem step120217 : Forces 17 181 17 [1,3,0,14,12,16,9,0,10,15,7,0,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step120218 : Forces 17 181 17 [1,3,0,14,12,0,9,16,10,15,7,0,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step120219 : Forces 17 181 17 [1,3,0,14,12,0,9,0,10,15,7,16,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab2e520e4c831439882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step120220 : Forces 17 181 17 [1,3,0,14,12,0,9,0,10,15,7,0,16,5,6,2] [] Required := by
  refine priced 10003 [(667,p 0x85062c6b1431892e5a0e4c831439882c518828c2),(666,p 0xc98c59321071e318a24418820c2)] ?_
  decide +kernel

theorem step95393 : Forces 17 181 16 [1,3,0,14,12,0,9,0,10,15,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120216⟩, True.intro⟩, True.intro⟩, step120217⟩, True.intro⟩, step120218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120219⟩, step120220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95394 : Forces 17 181 16 [1,3,0,14,12,0,9,0,10,0,7,15,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd59931492e520e4c831439882c518828c2),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step95395 : Forces 17 181 16 [1,3,0,14,12,0,9,0,10,0,7,0,15,5,6,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step75908 : Forces 17 181 15 [1,3,0,14,12,0,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step95389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95390⟩, True.intro⟩, True.intro⟩, step95391⟩, True.intro⟩, step95392⟩, True.intro⟩, step95393⟩, True.intro⟩, step95394⟩, step95395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95396 : Forces 17 181 16 [1,3,0,0,12,14,9,0,10,0,7,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step95397 : Forces 17 181 16 [1,3,15,0,12,14,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 10004 [(455,p 0x2185062cc98a497290712830841478c41852082902),(606,p 0x85b318b2e5a924c941c58841842082102),(530,p 0x759318b2e52924c841c2108),(227,p 0x1d64c62cb94a4884202108),(1212,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step120221 : Forces 17 181 17 [1,3,0,15,12,14,9,0,10,0,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step120222 : Forces 17 181 17 [1,3,16,15,12,14,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine collision 0 4 4 7 35 ?_
  decide +kernel

theorem step120223 : Forces 17 181 17 [1,3,0,15,12,14,9,16,10,0,7,0,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step120224 : Forces 17 181 17 [1,3,0,15,12,14,9,0,10,16,7,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step120225 : Forces 17 181 17 [1,3,0,15,12,14,9,0,10,0,7,16,0,5,6,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step120226 : Forces 17 181 17 [1,3,0,15,12,14,9,0,10,0,7,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step95398 : Forces 17 181 16 [1,3,0,15,12,14,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120223⟩, True.intro⟩, step120224⟩, True.intro⟩, step120225⟩, step120226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95399 : Forces 17 181 16 [1,3,0,0,12,14,9,15,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 10003 [(667,p 0x10c283166cc5245a902d4714a30f34618830c2),(666,p 0x1d64c62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step120227 : Forces 17 181 17 [1,3,0,0,12,14,9,0,10,15,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step120228 : Forces 17 181 17 [1,3,16,0,12,14,9,0,10,15,7,0,0,5,6,2] [] Required := by
  refine priced 4 [(1,p 0xeb263164c841c2908),(1,p 0x3ac98c5884202108)] ?_
  decide +kernel

theorem step150421 : Forces 17 181 18 [1,3,0,16,12,14,9,0,10,15,7,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step170518 : Forces 17 181 19 [1,3,17,16,12,14,9,0,10,15,7,0,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a),(4,p 0x861418b1ac50c624b96838a418420a),(12,p 0x861398b1ac50c624b948389418420a),(8,p 0x216cc62c631454941c420c),(4,p 0x6d9318b22420e),(2,p 0x6cc6304210)] ?_
  decide +kernel

theorem step170519 : Forces 17 181 19 [1,3,17,16,12,14,9,18,10,15,7,0,0,5,6,2] [] Required := by
  refine collision 3 5 7 9 28 ?_
  decide +kernel

theorem step170520 : Forces 17 181 19 [1,3,17,16,12,14,9,0,10,15,7,18,0,5,6,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step170521 : Forces 17 181 19 [1,3,17,16,12,14,9,0,10,15,7,0,18,5,6,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step150422 : Forces 17 181 18 [1,3,17,16,12,14,9,0,10,15,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step170518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170520⟩, step170521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150423 : Forces 17 181 18 [1,3,0,16,12,14,9,17,10,15,7,0,0,5,6,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step170522 : Forces 17 181 19 [1,3,0,16,12,14,9,0,10,15,7,17,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170523 : Forces 17 181 19 [1,3,18,16,12,14,9,0,10,15,7,17,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step170524 : Forces 17 181 19 [1,3,0,16,12,14,9,18,10,15,7,17,0,5,6,2] [] Required := by
  refine collision 3 5 7 9 28 ?_
  decide +kernel

theorem step170525 : Forces 17 181 19 [1,3,0,16,12,14,9,0,10,15,7,17,18,5,6,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step150424 : Forces 17 181 18 [1,3,0,16,12,14,9,0,10,15,7,17,0,5,6,2] [] Required := by
  refine splitGap ?_ step170522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150425 : Forces 17 181 18 [1,3,0,16,12,14,9,0,10,15,7,0,17,5,6,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step120229 : Forces 17 181 17 [1,3,0,16,12,14,9,0,10,15,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step150421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150424⟩, step150425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120230 : Forces 17 181 17 [1,3,0,0,12,14,9,16,10,15,7,0,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step120231 : Forces 17 181 17 [1,3,0,0,12,14,9,0,10,15,7,16,0,5,6,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step120232 : Forces 17 181 17 [1,3,0,0,12,14,9,0,10,15,7,0,16,5,6,2] [] Required := by
  refine priced 9999 [(784,p 0x84f62c631431892e520e250610828f2c518828c2),(392,p 0x64c62c992838b1c318818c2),(589,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step95400 : Forces 17 181 16 [1,3,0,0,12,14,9,0,10,15,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120228⟩, step120229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120231⟩, step120232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95401 : Forces 17 181 16 [1,3,0,0,12,14,9,0,10,0,7,15,0,5,6,2] [] Required := by
  refine priced 10001 [(105,p 0x2141ac20d5a1394932620e2d061282913c718838c2),(523,p 0x2141ac20d59b31492e5a0e250612828f34618830c2),(629,p 0x735a5ca524990838b1c318818c2),(52,p 0x1ad69729491084091c318818c2),(105,p 0x294a1218c6)] ?_
  decide +kernel

theorem step95402 : Forces 17 181 16 [1,3,0,0,12,14,9,0,10,0,7,0,15,5,6,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step75909 : Forces 17 181 15 [1,3,0,0,12,14,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step95396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95397⟩, step95398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95399⟩, True.intro⟩, step95400⟩, True.intro⟩, step95401⟩, step95402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75910 : Forces 17 181 15 [1,3,0,0,12,0,9,14,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 9999 [(81,p 0x430a0c599314916a40b51c992628f34618830c2),(242,p 0x430a0c599314916a40b51c992628f34518828c2),(483,p 0x4309cc599314916a40b51c990628f2c518828c2),(54,p 0x10b263165cb52478e628b24418820c2),(538,p 0xeb263165ca52478c628b1c318818c2),(107,p 0x6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step95403 : Forces 17 181 16 [1,3,0,0,12,0,9,0,10,14,7,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step95404 : Forces 17 181 16 [1,3,15,0,12,0,9,0,10,14,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step120233 : Forces 17 181 17 [1,3,0,15,12,0,9,0,10,14,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step120234 : Forces 17 181 17 [1,3,16,15,12,0,9,0,10,14,7,0,0,5,6,2] [] Required := by
  refine collision 2 4 8 11 31 ?_
  decide +kernel

theorem step150426 : Forces 17 181 18 [1,3,0,15,12,16,9,0,10,14,7,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step150427 : Forces 17 181 18 [1,3,17,15,12,16,9,0,10,14,7,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step150428 : Forces 17 181 18 [1,3,0,15,12,16,9,17,10,14,7,0,0,5,6,2] [] Required := by
  refine collision 3 5 7 9 27 ?_
  decide +kernel

theorem step150429 : Forces 17 181 18 [1,3,0,15,12,16,9,0,10,14,7,17,0,5,6,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step150430 : Forces 17 181 18 [1,3,0,15,12,16,9,0,10,14,7,0,17,5,6,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step120235 : Forces 17 181 17 [1,3,0,15,12,16,9,0,10,14,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step150426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150429⟩, step150430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120236 : Forces 17 181 17 [1,3,0,15,12,0,9,16,10,14,7,0,0,5,6,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc58c62863124c831439882c518828c2),(834,p 0x759318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step150431 : Forces 17 181 18 [1,3,0,15,12,0,9,0,10,14,7,16,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step150432 : Forces 17 181 18 [1,3,17,15,12,0,9,0,10,14,7,16,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step170526 : Forces 17 181 19 [1,3,0,15,12,17,9,0,10,14,7,16,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170527 : Forces 17 181 19 [1,3,18,15,12,17,9,0,10,14,7,16,0,5,6,2] [] Required := by
  refine collision 0 4 9 12 37 ?_
  decide +kernel

theorem step170528 : Forces 17 181 19 [1,3,0,15,12,17,9,18,10,14,7,16,0,5,6,2] [] Required := by
  refine collision 6 9 9 12 37 ?_
  decide +kernel

theorem step170529 : Forces 17 181 19 [1,3,0,15,12,17,9,0,10,14,7,16,18,5,6,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step150433 : Forces 17 181 18 [1,3,0,15,12,17,9,0,10,14,7,16,0,5,6,2] [] Required := by
  refine splitGap ?_ step170526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150434 : Forces 17 181 18 [1,3,0,15,12,0,9,17,10,14,7,16,0,5,6,2] [] Required := by
  refine collision 3 5 7 9 27 ?_
  decide +kernel

theorem step150435 : Forces 17 181 18 [1,3,0,15,12,0,9,0,10,14,7,16,17,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e549314398834618830c2),(4,p 0x2e5a0e548314398834618830c2),(12,p 0x2e520e4c8314398834518828c2),(8,p 0x15250722398a24418820c2),(4,p 0x1121071e318a1c318818c2),(2,p 0x8420318c1c318818c2)] ?_
  decide +kernel

theorem step120237 : Forces 17 181 17 [1,3,0,15,12,0,9,0,10,14,7,16,0,5,6,2] [] Required := by
  refine splitGap ?_ step150431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150432⟩, True.intro⟩, True.intro⟩, step150433⟩, True.intro⟩, step150434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120238 : Forces 17 181 17 [1,3,0,15,12,0,9,0,10,14,7,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step95405 : Forces 17 181 16 [1,3,0,15,12,0,9,0,10,14,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120234⟩, True.intro⟩, True.intro⟩, step120235⟩, True.intro⟩, step120236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120237⟩, step120238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95406 : Forces 17 181 16 [1,3,0,0,12,15,9,0,10,14,7,0,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step95407 : Forces 17 181 16 [1,3,0,0,12,0,9,15,10,14,7,0,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step95408 : Forces 17 181 16 [1,3,0,0,12,0,9,0,10,14,7,15,0,5,6,2] [] Required := by
  refine priced 10003 [(323,p 0x2141ac20d5906a8735264c41cb9262913c718838c2),(322,p 0x10a0d6106ac6b545cb41c990628f2c518828c2),(645,p 0x21080c63091c318818c2),(323,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step95409 : Forces 17 181 16 [1,3,0,0,12,0,9,0,10,14,7,0,15,5,6,2] [] Required := by
  refine priced 9999 [(476,p 0x10a0c58d62863125cb41c990628f2c518828c2),(953,p 0x3263164c841c78c628b1c318818c2),(952,p 0x32631644841c78c62891c318818c2)] ?_
  decide +kernel

theorem step75911 : Forces 17 181 15 [1,3,0,0,12,0,9,0,10,14,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step95403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95404⟩, step95405⟩, True.intro⟩, step95406⟩, True.intro⟩, step95407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95408⟩, step95409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75912 : Forces 17 181 15 [1,3,0,0,12,0,9,0,10,0,7,14,0,5,6,2] [] Required := by
  refine priced 9999 [(256,p 0x42835841ab3a629264b41ca92628f3c618830c2),(257,p 0x42835841ab36629264b41c992628f34618830c2),(128,p 0x42835841ab3662925cb41c990628f34518828c2),(128,p 0x4283583dab3262925ca41c990628f2c518828c2),(385,p 0x5a9421080c63091c318818c2)] ?_
  decide +kernel

theorem step75913 : Forces 17 181 15 [1,3,0,0,12,0,9,0,10,0,7,0,14,5,6,2] [] Required := by
  refine priced 10000 [(270,p 0x21418b3662925cb41c992628f34618830c2),(541,p 0x213d8b325a925ca41c990628f2c518828c2),(270,p 0x19318b2e52924c841c78c628b24318818c2),(270,p 0x19318b2e529244841c78c62891c318818c2)] ?_
  decide +kernel

theorem step58632 : Forces 17 181 14 [1,3,0,0,12,0,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step75906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75907⟩, step75908⟩, True.intro⟩, step75909⟩, True.intro⟩, step75910⟩, True.intro⟩, step75911⟩, True.intro⟩, step75912⟩, step75913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35364 : Forces 17 181 13 [1,3,0,0,12,0,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58632
  decide +kernel

end Pure17L181
