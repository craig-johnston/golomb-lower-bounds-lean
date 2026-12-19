import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step53576 : Forces 17 181 13 [1,3,0,0,0,9,0,10,0,0,8,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166d931282e51cc4cf34618830c2),(4,p 0x10c283166d92d282e51cc44f34618830c2),(12,p 0x10c273166d92d282a49cc44f34518828c2),(8,p 0x10b6631665729282641cc3cb24418820c2),(4,p 0x36c98c59729292239cc3491c318818c2),(2,p 0x3663185494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step53577 : Forces 17 181 13 [1,3,12,0,0,9,0,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step90322 : Forces 17 181 15 [1,3,0,12,0,9,0,10,0,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36c98941728e626394834618830c2),(4,p 0x861418b36c96941728e622394834618830c2),(12,p 0x861398b36c96941524e622394834518828c2),(8,p 0x85b318b32b94941320e61e294824418820c2),(4,p 0x6d9318b2e5252447398314a1c318818c2),(2,p 0x6cc630a92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step90323 : Forces 17 181 15 [1,3,14,12,0,9,0,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630a92948739c294a)] ?_
  decide +kernel

theorem step90324 : Forces 17 181 15 [1,3,0,12,14,9,0,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(185,p 0x430a0c59b64c4a0b94730939441c834618830c2),(371,p 0x430a0c59b64b4a0b94730839439c834618830c2),(185,p 0x4309cc59964b4a0a92730839439c834618830c2),(185,p 0x216cc62ccae52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step113525 : Forces 17 181 16 [1,3,0,12,0,9,14,10,0,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b64c4a05a4e292626394834618830c2),(4,p 0x430a0c59b64b4a05a4e292622394834618830c2),(12,p 0x4309cc59b64b4a0524e252622394834518828c2),(8,p 0x216cc62ccae525025271e294824418820c2),(4,p 0xdb263165ca4a4314a1c318818c2),(2,p 0x3663185494a4294a1c318818c2)] ?_
  decide +kernel

theorem step113526 : Forces 17 181 16 [1,3,15,12,0,9,14,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663185494a4294a)] ?_
  decide +kernel

theorem step113527 : Forces 17 181 16 [1,3,0,12,15,9,14,10,0,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step143873 : Forces 17 181 17 [1,3,0,12,0,9,14,10,15,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step143874 : Forces 17 181 17 [1,3,16,12,0,9,14,10,15,0,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59729491a2948),(1,p 0x18c60a528294a)] ?_
  decide +kernel

theorem step143875 : Forces 17 181 17 [1,3,0,12,16,9,14,10,15,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step143876 : Forces 17 181 17 [1,3,0,12,0,9,14,10,15,16,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step143877 : Forces 17 181 17 [1,3,0,12,0,9,14,10,15,0,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step143878 : Forces 17 181 17 [1,3,0,12,0,9,14,10,15,0,8,0,16,6,5,2] [] Required := by
  refine priced 10000 [(208,p 0x85062cd98a48b5205a8e294622394834618830c2),(417,p 0x4283166cc5245a9029472239482c518828c2),(625,p 0xd98c59729491e314824418820c2)] ?_
  decide +kernel

theorem step113528 : Forces 17 181 16 [1,3,0,12,0,9,14,10,15,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143874⟩, True.intro⟩, step143875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143876⟩, True.intro⟩, step143877⟩, step143878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113529 : Forces 17 181 16 [1,3,0,12,0,9,14,10,0,15,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step113530 : Forces 17 181 16 [1,3,0,12,0,9,14,10,0,0,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step113531 : Forces 17 181 16 [1,3,0,12,0,9,14,10,0,0,8,0,15,6,5,2] [] Required := by
  refine priced 9997 [(227,p 0x10a0c59d64b4a05a4e252622394834518828c2),(398,p 0x109ec5995cb4a0524e252622394834518828c2),(227,p 0x109ec5995cb4a0524e25262239482c518828c2),(284,p 0x3263165d525281a294824418820c2)] ?_
  decide +kernel

theorem step90325 : Forces 17 181 15 [1,3,0,12,0,9,14,10,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113526⟩, True.intro⟩, step113527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113528⟩, step113529⟩, True.intro⟩, step113530⟩, step113531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113532 : Forces 17 181 16 [1,3,0,12,0,9,0,10,14,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a41728e626394834618830c2),(4,p 0x430a0c59b314916a41728e622394834618830c2),(12,p 0x4309cc59b314916a41524e622394834518828c2),(8,p 0x42d98c5992d4914a41320e61e294824418820c2),(4,p 0x6d9318b2e5292447398314a1c318818c2),(2,p 0x1b318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step113533 : Forces 17 181 16 [1,3,15,12,0,9,0,10,14,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a50739c294a)] ?_
  decide +kernel

theorem step113534 : Forces 17 181 16 [1,3,0,12,15,9,0,10,14,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step113535 : Forces 17 181 16 [1,3,0,12,0,9,15,10,14,0,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step113536 : Forces 17 181 16 [1,3,0,12,0,9,0,10,14,15,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c6b14318918c41728e622414834618830c2),(555,p 0x85b318b18c51320e61a314824418820c2)] ?_
  decide +kernel

theorem step143879 : Forces 17 181 17 [1,3,0,12,0,9,0,10,14,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a41728e626394834618830c2),(4,p 0x2141ac20d59b314916a41728e622394834618830c2),(12,p 0x2141ac1cd59b314916a41524e622394834518828c2),(8,p 0x109ad6192d4914a41320e61e294824418820c2),(4,p 0x35ad2e5292447398314a1c318818c2),(2,p 0x35ad14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step143880 : Forces 17 181 17 [1,3,16,12,0,9,0,10,14,0,8,15,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d6106acd98a48c520a9273111ca40c51862883142),(1539,p 0xa52839ce)] ?_
  decide +kernel

theorem step143881 : Forces 17 181 17 [1,3,0,12,16,9,0,10,14,0,8,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d6106acd98a48c520b94730939439c834618830c2)] ?_
  decide +kernel

theorem step166644 : Forces 17 181 18 [1,3,0,12,0,9,16,10,14,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step175579 : Forces 17 181 19 [1,3,17,12,0,9,16,10,14,0,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a3131ca40c51862883142),(4,p 0x8506b083566cc5245a902d4714a3111ca40c51862883142),(12,p 0x42835839ab3662922d4814a3911ca40c51852882942),(8,p 0x2135ac325a9229481e2948),(4,p 0x6b5a5ca524314a),(2,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step175580 : Forces 17 181 19 [1,3,17,12,18,9,16,10,14,0,8,15,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x10a0d6106acc98a48b5205a8e)] ?_
  decide +kernel

theorem step175581 : Forces 17 181 19 [1,3,17,12,0,9,16,10,14,18,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step175582 : Forces 17 181 19 [1,3,17,12,0,9,16,10,14,0,8,15,18,6,5,2] [] Required := by
  refine collision 2 4 12 15 29 ?_
  decide +kernel

theorem step166645 : Forces 17 181 18 [1,3,17,12,0,9,16,10,14,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175581⟩, True.intro⟩, True.intro⟩, step175582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166646 : Forces 17 181 18 [1,3,0,12,17,9,16,10,14,0,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step166647 : Forces 17 181 18 [1,3,0,12,0,9,16,10,14,17,8,15,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 40 ?_
  decide +kernel

theorem step166648 : Forces 17 181 18 [1,3,0,12,0,9,16,10,14,0,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step143882 : Forces 17 181 17 [1,3,0,12,0,9,16,10,14,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166645⟩, True.intro⟩, step166646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166647⟩, True.intro⟩, True.intro⟩, step166648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143883 : Forces 17 181 17 [1,3,0,12,0,9,0,10,14,16,8,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step143884 : Forces 17 181 17 [1,3,0,12,0,9,0,10,14,0,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b314918a41728e626394834618830c2),(4,p 0x1b314916a41728e622394834618830c2),(12,p 0x1b314916a41524e622394834518828c2),(8,p 0x192d4914a41320e61e294824418820c2),(4,p 0x2e5292447398314a1c318818c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step113537 : Forces 17 181 16 [1,3,0,12,0,9,0,10,14,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step143879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143880⟩, True.intro⟩, step143881⟩, True.intro⟩, step143882⟩, True.intro⟩, True.intro⟩, step143883⟩, True.intro⟩, True.intro⟩, step143884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113538 : Forces 17 181 16 [1,3,0,12,0,9,0,10,14,0,8,0,15,6,5,2] [] Required := by
  refine priced 10003 [(657,p 0x10a0c59b314916a41728e622394834618830c2),(50,p 0x10a0c5992d4916a41324e61e314824418820c2),(303,p 0xd98c5972d4914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step90326 : Forces 17 181 15 [1,3,0,12,0,9,0,10,14,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113533⟩, True.intro⟩, step113534⟩, True.intro⟩, step113535⟩, True.intro⟩, True.intro⟩, step113536⟩, True.intro⟩, step113537⟩, step113538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113539 : Forces 17 181 16 [1,3,0,12,0,9,0,10,0,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e626394834618830c2),(4,p 0x430a0c58d628c96941728e622394834618830c2),(12,p 0x4309cc58d628c96941524e622394834518828c2),(8,p 0x42d98c58c628b94941320e61e294824418820c2),(4,p 0x1b64c62c5252447398314a1c318818c2),(2,p 0x1b318c12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step113540 : Forces 17 181 16 [1,3,15,12,0,9,0,10,0,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c294a)] ?_
  decide +kernel

theorem step113541 : Forces 17 181 16 [1,3,0,12,15,9,0,10,0,14,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(278,p 0x2185062c6b1464c4a0b94730839441c834618830c2),(278,p 0x2185062c6b1464c4a0a92730839441c834618830c2),(555,p 0x10b66316318a2e52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step113542 : Forces 17 181 16 [1,3,0,12,0,9,15,10,0,14,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(522,p 0x2185062c731464c4a05a4e292622414834618830c2),(435,p 0x10b66316318a2e525025271e314824418820c2),(173,p 0x3ec98c59525281a294824418820c2),(87,p 0x18c6094a418c6)] ?_
  decide +kernel

theorem step113543 : Forces 17 181 16 [1,3,0,12,0,9,0,10,15,14,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c6b14318918c41728e622414834618830c2),(555,p 0x85b318b18c51320e61a314824418820c2)] ?_
  decide +kernel

theorem step113544 : Forces 17 181 16 [1,3,0,12,0,9,0,10,0,14,8,15,0,6,5,2] [] Required := by
  refine priced 5002 [(345,p 0x2141ac20d58e6a8c98941728e622414834618830c2),(172,p 0x35ad12948739c294a1c318818c2),(345,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step113545 : Forces 17 181 16 [1,3,0,12,0,9,0,10,0,14,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(655,p 0x10a0c58d628c96941728e622394834618830c2),(59,p 0x109ec58c628b96941320e61e314824418820c2),(298,p 0x6cc62cb94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step90327 : Forces 17 181 15 [1,3,0,12,0,9,0,10,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113540⟩, True.intro⟩, step113541⟩, True.intro⟩, step113542⟩, True.intro⟩, step113543⟩, True.intro⟩, True.intro⟩, step113544⟩, step113545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90328 : Forces 17 181 15 [1,3,0,12,0,9,0,10,0,0,8,14,0,6,5,2] [] Required := by
  refine priced 10006 [(152,p 0x42835841ab3ac98941728e622414834618830c2),(303,p 0x42835841ab36c98941728e622394834618830c2),(303,p 0x42835841ab36c96941524e622394834618830c2),(909,p 0xa92948739c18c6)] ?_
  decide +kernel

theorem step90329 : Forces 17 181 15 [1,3,0,12,0,9,0,10,0,0,8,0,14,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x21418b3ac96941728e622414834618830c2),(555,p 0x1d318b2eb94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step71669 : Forces 17 181 14 [1,3,0,12,0,9,0,10,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90323⟩, True.intro⟩, step90324⟩, True.intro⟩, step90325⟩, True.intro⟩, step90326⟩, step90327⟩, True.intro⟩, step90328⟩, step90329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53578 : Forces 17 181 13 [1,3,0,12,0,9,0,10,0,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71669
  decide +kernel

theorem step53579 : Forces 17 181 13 [1,3,0,0,12,9,0,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 9995 [(271,p 0x861418b3ac98941728e612729134618830c2),(317,p 0x861418b36c98941728e612729134618830c2),(45,p 0x861418b32c96941524e610728f34618830c2),(227,p 0x42c98c5975494a088e730b24318818c2),(135,p 0x3a63185d325281073891c318818c2),(362,p 0xd98c61725290e73891c318818c2)] ?_
  decide +kernel

theorem step53580 : Forces 17 181 13 [1,3,0,0,0,9,12,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x861418b3ac98940b49c524c4d134618830c2),(208,p 0x42e9ac5995ca4a04a4e3cd24418820c2),(208,p 0x42d98c5995ca4a04a4e3cd24418820c2),(834,p 0x1d64c62cba64a503491c318818c2),(833,p 0x2108)] ?_
  decide +kernel

theorem step90330 : Forces 17 181 15 [1,3,0,0,0,9,0,10,12,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629231482e51cc4cf34618830c2),(4,p 0x861418b3662922d482e51cc44f34618830c2),(12,p 0x861398b3662922d482a49cc44f34518828c2),(8,p 0x85b318b325a9229482641cc3cb24418820c2),(4,p 0x36c98c59729492239cc3491c318818c2),(2,p 0xd98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step90331 : Forces 17 181 15 [1,3,14,0,0,9,0,10,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052941ce7162108)] ?_
  decide +kernel

theorem step113546 : Forces 17 181 16 [1,3,0,14,0,9,0,10,12,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a41728e626394834618830c2),(4,p 0x430a0c59b314916a41728e622394834618830c2),(12,p 0x4309cc59b314916a41524e622394834518828c2),(8,p 0x42d98c5992d4914a41320e61e294824418820c2),(4,p 0x6d9318b2e5292447398314a1c318818c2),(2,p 0x1b318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step113547 : Forces 17 181 16 [1,3,15,14,0,9,0,10,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a50739c294a)] ?_
  decide +kernel

theorem step113548 : Forces 17 181 16 [1,3,0,14,15,9,0,10,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2185062cd98a48c520b94730939439c834618830c2),(208,p 0x2185062cc98a48b520a92730839439c834618830c2),(417,p 0x10b6631664b52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step143885 : Forces 17 181 17 [1,3,0,14,0,9,15,10,12,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step143886 : Forces 17 181 17 [1,3,16,14,0,9,15,10,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 34 ?_
  decide +kernel

theorem step143887 : Forces 17 181 17 [1,3,0,14,16,9,15,10,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step143888 : Forces 17 181 17 [1,3,0,14,0,9,15,10,12,16,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step143889 : Forces 17 181 17 [1,3,0,14,0,9,15,10,12,0,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step143890 : Forces 17 181 17 [1,3,0,14,0,9,15,10,12,0,8,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 14 22 ?_
  decide +kernel

theorem step113549 : Forces 17 181 16 [1,3,0,14,0,9,15,10,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143886⟩, True.intro⟩, step143887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143888⟩, True.intro⟩, step143889⟩, step143890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113550 : Forces 17 181 16 [1,3,0,14,0,9,0,10,12,15,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c6b14318918c41728e626394834618830c2),(555,p 0x85b318b18c51320e61a314824418820c2)] ?_
  decide +kernel

theorem step143891 : Forces 17 181 17 [1,3,0,14,0,9,0,10,12,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a41728e626394834618830c2),(4,p 0x2141ac20d59b314916a41728e622394834618830c2),(12,p 0x2141ac1cd59b314916a41524e622394834518828c2),(8,p 0x109ad6192d4914a41320e61e294824418820c2),(4,p 0x35ad2e5292447398314a1c318818c2),(2,p 0x35ad14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step143892 : Forces 17 181 17 [1,3,16,14,0,9,0,10,12,0,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a50739c294a)] ?_
  decide +kernel

theorem step143893 : Forces 17 181 17 [1,3,0,14,16,9,0,10,12,0,8,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d6106acd98a48c520b94730939439c834618830c2)] ?_
  decide +kernel

theorem step166649 : Forces 17 181 18 [1,3,0,14,0,9,16,10,12,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step166650 : Forces 17 181 18 [1,3,17,14,0,9,16,10,12,0,8,15,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step166651 : Forces 17 181 18 [1,3,0,14,17,9,16,10,12,0,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step166652 : Forces 17 181 18 [1,3,0,14,0,9,16,10,12,17,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step166653 : Forces 17 181 18 [1,3,0,14,0,9,16,10,12,0,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step143894 : Forces 17 181 17 [1,3,0,14,0,9,16,10,12,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166650⟩, True.intro⟩, step166651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166652⟩, True.intro⟩, True.intro⟩, step166653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143895 : Forces 17 181 17 [1,3,0,14,0,9,0,10,12,16,8,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x42835841ab1ad51728e622394834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step143896 : Forces 17 181 17 [1,3,0,14,0,9,0,10,12,0,8,15,16,6,5,2] [] Required := by
  refine collision 7 9 12 14 22 ?_
  decide +kernel

theorem step113551 : Forces 17 181 16 [1,3,0,14,0,9,0,10,12,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step143891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143892⟩, True.intro⟩, step143893⟩, True.intro⟩, step143894⟩, True.intro⟩, True.intro⟩, step143895⟩, True.intro⟩, True.intro⟩, step143896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113552 : Forces 17 181 16 [1,3,0,14,0,9,0,10,12,0,8,0,15,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0c59b314916a41728e622394834618830c2),(666,p 0x19318b2e5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step90332 : Forces 17 181 15 [1,3,0,14,0,9,0,10,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113547⟩, True.intro⟩, step113548⟩, True.intro⟩, step113549⟩, True.intro⟩, True.intro⟩, step113550⟩, True.intro⟩, step113551⟩, step113552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90333 : Forces 17 181 15 [1,3,0,0,14,9,0,10,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(645,p 0x430a0c59b314918a41728e612728f34618830c2),(215,p 0x42d98c5972d4914a41320e60e728d24418820c2),(215,p 0x3a63182d4a0e73891c318818c2),(108,p 0x366318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step90334 : Forces 17 181 15 [1,3,0,0,0,9,14,10,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x430a0c59b314918a40b51c528c4d134618830c2),(416,p 0x10ba6b1664b52452903cd24418820c2),(139,p 0x10b6631664b52452903cb24418820c2),(139,p 0x759318b2e52923491c318818c2),(278,p 0x1d64c62c5a943491c318818c2),(139,p 0x1b64c62c5a943491c318818c2)] ?_
  decide +kernel

theorem step90335 : Forces 17 181 15 [1,3,0,0,0,9,0,10,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step90336 : Forces 17 181 15 [1,3,0,0,0,9,0,10,12,0,8,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step90337 : Forces 17 181 15 [1,3,0,0,0,9,0,10,12,0,8,0,14,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x21418b3662922d482e51cc44f34618830c2),(666,p 0xc98c59729492239cc3491c318818c2)] ?_
  decide +kernel

theorem step71670 : Forces 17 181 14 [1,3,0,0,0,9,0,10,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90331⟩, step90332⟩, step90333⟩, True.intro⟩, step90334⟩, True.intro⟩, True.intro⟩, step90335⟩, True.intro⟩, step90336⟩, step90337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53581 : Forces 17 181 13 [1,3,0,0,0,9,0,10,12,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71670
  decide +kernel

theorem step90338 : Forces 17 181 15 [1,3,0,0,0,9,0,10,0,12,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282e51cc4cf34618830c2),(4,p 0x861418b1ac5192d282e51cc44f34618830c2),(12,p 0x861398b1ac5192d282a49cc44f34518828c2),(8,p 0x85b318b18c51729282641cc3cb24418820c2),(4,p 0xdb2631629292239cc3491c318818c2),(2,p 0xd98c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step90339 : Forces 17 181 15 [1,3,14,0,0,9,0,10,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a521ce7162108)] ?_
  decide +kernel

theorem step90340 : Forces 17 181 15 [1,3,0,14,0,9,0,10,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(491,p 0x430a0c58e628c98941728e622414834618830c2),(388,p 0x42d98c58c628b94941320e61e314824418820c2),(180,p 0x42d98c58c628b94941120e61e314824418820c2),(52,p 0x42d98c58c628b94941120e61a294824418820c2),(26,p 0x1b64c62c4a52447398294a1c318818c2),(103,p 0x318c12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step90341 : Forces 17 181 15 [1,3,0,0,14,9,0,10,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(533,p 0x430a0c58e628c98941728e612729134618830c2),(267,p 0x42d98c58c628b94941120e60e728d24418820c2),(133,p 0x10b263165494a088e730b1c318818c2),(134,p 0xeb263165494a088e730b1c318818c2),(400,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step113553 : Forces 17 181 16 [1,3,0,0,0,9,14,10,0,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49c524c4cf34618830c2),(4,p 0x430a0c58d628c96940b49c524c44f34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c44f34518828c2),(8,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(4,p 0x1b64c62c52523491c318818c2),(2,p 0x6cc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step113554 : Forces 17 181 16 [1,3,15,0,0,9,14,10,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182529162108)] ?_
  decide +kernel

theorem step143897 : Forces 17 181 17 [1,3,0,15,0,9,14,10,0,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step143898 : Forces 17 181 17 [1,3,16,15,0,9,14,10,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step143899 : Forces 17 181 17 [1,3,0,15,16,9,14,10,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x861418b1cc519312816938a4984a4a34618830c2),(476,p 0x216cc62c63145ca4a04a4e24418820c2),(477,p 0x1d64c62c4a521c318818c2)] ?_
  decide +kernel

theorem step143900 : Forces 17 181 17 [1,3,0,15,0,9,14,10,16,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x430a0c58e6286312318826414834618830c2),(476,p 0x10b66316318a1e294824418820c2),(477,p 0x1d64c62c314a1c318818c2)] ?_
  decide +kernel

theorem step143901 : Forces 17 181 17 [1,3,0,15,0,9,14,10,0,12,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step143902 : Forces 17 181 17 [1,3,0,15,0,9,14,10,0,12,8,0,16,6,5,2] [] Required := by
  refine priced 9997 [(312,p 0x85062c831464c4a05a4e292626414834618830c2),(313,p 0x3a6316318a2e525025271e314824418820c2),(625,p 0xd98c59525281a294824318818c2),(625,p 0xc98c59525281a29481c318818c2)] ?_
  decide +kernel

theorem step113555 : Forces 17 181 16 [1,3,0,15,0,9,14,10,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143898⟩, True.intro⟩, step143899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143900⟩, True.intro⟩, True.intro⟩, step143901⟩, step143902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113556 : Forces 17 181 16 [1,3,0,0,15,9,14,10,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step113557 : Forces 17 181 16 [1,3,0,0,0,9,14,10,15,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(119,p 0x861418b20c50d62463104d134618830c2),(357,p 0x861418b1ac50c62463104d134618830c2),(476,p 0xfb263163491c318818c2),(953,p 0xeb263163491c318818c2)] ?_
  decide +kernel

theorem step113558 : Forces 17 181 16 [1,3,0,0,0,9,14,10,0,12,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step113559 : Forces 17 181 16 [1,3,0,0,0,9,14,10,0,12,8,0,15,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x10a0c590628d98940b49c5a4c4d134618830c2),(667,p 0x19318b2a4a5034b1c318818c2),(1333,p 0x64c62c52523491c318818c2)] ?_
  decide +kernel

theorem step90342 : Forces 17 181 15 [1,3,0,0,0,9,14,10,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113554⟩, step113555⟩, step113556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113557⟩, True.intro⟩, True.intro⟩, step113558⟩, step113559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90343 : Forces 17 181 15 [1,3,0,0,0,9,0,10,14,12,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x430a0c58e628631231882e51cc4cf34618830c2),(513,p 0x10b66316318a2641cc3cd24418820c2),(256,p 0x6cc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step90344 : Forces 17 181 15 [1,3,0,0,0,9,0,10,0,12,8,14,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x42835841ab1ed51931282e51cc44f34618830c2),(333,p 0x94a439ce2c91c318818c2),(1000,p 0x12948739c59218c6)] ?_
  decide +kernel

theorem step90345 : Forces 17 181 15 [1,3,0,0,0,9,0,10,0,12,8,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71671 : Forces 17 181 14 [1,3,0,0,0,9,0,10,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90339⟩, step90340⟩, step90341⟩, True.intro⟩, step90342⟩, True.intro⟩, step90343⟩, True.intro⟩, True.intro⟩, step90344⟩, step90345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53582 : Forces 17 181 13 [1,3,0,0,0,9,0,10,0,12,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71671
  decide +kernel

theorem step53583 : Forces 17 181 13 [1,3,0,0,0,9,0,10,0,0,8,12,0,6,5,2] [] Required := by
  refine priced 10002 [(66,p 0x8506b0835675931282e51cc4d134618830c2),(304,p 0x8506b0835675931282e51cc45134618830c2),(67,p 0x8506b083566d931282e51cc44f34618830c2),(251,p 0x8506b083566d931282a49cc44f34618830c2),(13,p 0x8506b0735665729282649cc3cd24418820c2),(556,p 0x6b5a5d325282239cc2c91c318818c2),(53,p 0x12948739c2108)] ?_
  decide +kernel

theorem step53584 : Forces 17 181 13 [1,3,0,0,0,9,0,10,0,0,8,0,12,6,5,2] [] Required := by
  refine priced 9998 [(652,p 0x4283166d92d282e51cc44f34618830c2),(218,p 0x3663165d525282239cc34b24318818c2),(217,p 0x3663165d525282239cc3491c318818c2),(217,p 0x63185d525282239cc3491c318818c2),(218,p 0x5494a42108)] ?_
  decide +kernel

theorem step28832 : Forces 17 181 12 [1,3,0,0,0,9,0,10,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53577⟩, step53578⟩, step53579⟩, True.intro⟩, step53580⟩, True.intro⟩, step53581⟩, step53582⟩, True.intro⟩, step53583⟩, step53584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12018 : Forces 17 181 11 [1,3,0,0,0,9,0,10,0,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28832
  decide +kernel

theorem step53585 : Forces 17 181 13 [1,3,0,0,0,9,0,0,10,0,8,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166cc524cae51cc4cf34618830c2),(4,p 0x10c283166cc524bae51cc44f34618830c2),(12,p 0x10c273166cc524baa49cc44f34518828c2),(8,p 0x10b6631664b524aa641cc3cb24418820c2),(4,p 0xdb263165ca5248a239cc3491c318818c2),(2,p 0x366318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step53586 : Forces 17 181 13 [1,3,12,0,0,9,0,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5111ce7162108)] ?_
  decide +kernel

end Pure17L181
