import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step53666 : Forces 17 181 13 [1,3,0,0,0,10,0,9,0,0,8,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166d931282e51cc4cf34618830c2),(4,p 0x10c283166d92d282e51cc44f34618830c2),(12,p 0x10c273166d92d282a49cc44f34518828c2),(8,p 0x10b6631665729282641cc3cb24418820c2),(4,p 0x36c98c59729292239cc3491c318818c2),(2,p 0x3663185494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step53667 : Forces 17 181 13 [1,3,12,0,0,10,0,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step90578 : Forces 17 181 15 [1,3,0,12,0,10,0,9,0,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36c98941728e626394834618830c2),(4,p 0x861418b36c96941728e622394834618830c2),(12,p 0x861398b36c96941524e622394834518828c2),(8,p 0x85b318b32b94941320e61e294824418820c2),(4,p 0x6d9318b2e5252447398314a1c318818c2),(2,p 0x6cc630a92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step90579 : Forces 17 181 15 [1,3,14,12,0,10,0,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630a92948739c294a)] ?_
  decide +kernel

theorem step90580 : Forces 17 181 15 [1,3,0,12,14,10,0,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x430a0c59b64c4a0b94730939441c834618830c2),(139,p 0x430a0c59b64b4a0a92730839441c834618830c2),(69,p 0x430a0c59964b4a0a92730839441c834618830c2),(35,p 0x430a0c59964b4a0a92730839439c834618830c2),(69,p 0x4309cc59964b4a0a92730839439c834618830c2),(209,p 0x10b263165d729282241cc24418820c2)] ?_
  decide +kernel

theorem step114127 : Forces 17 181 16 [1,3,0,12,0,10,14,9,0,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b64c4a05a4e292626394834618830c2),(4,p 0x430a0c59b64b4a05a4e292622394834618830c2),(12,p 0x4309cc59b64b4a0524e252622394834518828c2),(8,p 0x216cc62ccae525025271e294824418820c2),(4,p 0xdb263165ca4a4314a1c318818c2),(2,p 0x3663185494a4294a1c318818c2)] ?_
  decide +kernel

theorem step114128 : Forces 17 181 16 [1,3,15,12,0,10,14,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663185494a4294a)] ?_
  decide +kernel

theorem step114129 : Forces 17 181 16 [1,3,0,12,15,10,14,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(227,p 0x10c283166d9312816938a4984a4a34618830c2),(455,p 0x861418b36c96940b49c524c34618830c2),(227,p 0x42d98c5995ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step114130 : Forces 17 181 16 [1,3,0,12,0,10,14,9,15,0,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step114131 : Forces 17 181 16 [1,3,0,12,0,10,14,9,0,15,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step114132 : Forces 17 181 16 [1,3,0,12,0,10,14,9,0,0,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step114133 : Forces 17 181 16 [1,3,0,12,0,10,14,9,0,0,8,0,15,6,5,2] [] Required := by
  refine priced 9997 [(227,p 0x10a0c59d64b4a05a4e252622394834518828c2),(398,p 0x109ec5995cb4a0524e252622394834518828c2),(227,p 0x109ec5995cb4a0524e25262239482c518828c2),(284,p 0x3263165d525281a294824418820c2)] ?_
  decide +kernel

theorem step90581 : Forces 17 181 15 [1,3,0,12,0,10,14,9,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114128⟩, True.intro⟩, step114129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114130⟩, step114131⟩, True.intro⟩, step114132⟩, step114133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114134 : Forces 17 181 16 [1,3,0,12,0,10,0,9,14,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a41728e626394834618830c2),(4,p 0x430a0c59b314916a41728e622394834618830c2),(12,p 0x4309cc59b314916a41524e622394834518828c2),(8,p 0x42d98c5992d4914a41320e61e294824418820c2),(4,p 0x6d9318b2e5292447398314a1c318818c2),(2,p 0x1b318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step114135 : Forces 17 181 16 [1,3,15,12,0,10,0,9,14,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a50739c294a)] ?_
  decide +kernel

theorem step114136 : Forces 17 181 16 [1,3,0,12,15,10,0,9,14,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(486,p 0x2185062cd98a48c520b94730939439c834618830c2),(139,p 0x2185062cc98a48b520a92730839439c834618830c2),(347,p 0x10b6631664b52452904c839839ca24418820c2),(70,p 0x859318b2e5a9229482239cc24418820c2)] ?_
  decide +kernel

theorem step114137 : Forces 17 181 16 [1,3,0,12,0,10,15,9,14,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(500,p 0x2185062cd98a48c5205a8e294626414834618830c2),(167,p 0x85d318b325a9229481a314824418820c2),(333,p 0x85b318b325a9229481a314824418820c2),(167,p 0x42d98c59729491a294824418820c2)] ?_
  decide +kernel

theorem step114138 : Forces 17 181 16 [1,3,0,12,0,10,0,9,14,15,8,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step114139 : Forces 17 181 16 [1,3,0,12,0,10,0,9,14,0,8,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step114140 : Forces 17 181 16 [1,3,0,12,0,10,0,9,14,0,8,0,15,6,5,2] [] Required := by
  refine priced 10003 [(657,p 0x10a0c59b314916a41728e622394834618830c2),(50,p 0x10a0c5992d4916a41324e61e314824418820c2),(303,p 0xd98c5972d4914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step90582 : Forces 17 181 15 [1,3,0,12,0,10,0,9,14,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114135⟩, True.intro⟩, step114136⟩, True.intro⟩, step114137⟩, True.intro⟩, True.intro⟩, step114138⟩, True.intro⟩, step114139⟩, step114140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90583 : Forces 17 181 15 [1,3,0,12,0,10,0,9,0,14,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(370,p 0x430a0c58e628c98941728e622414834618830c2),(186,p 0x430a0c58d628c98941728e622414834618830c2),(185,p 0x42d98c58c628b94941320e61e314824418820c2),(185,p 0x42d98c58c628b94941320e61a314824418820c2),(185,p 0x1f64c62ca92941120e61a294824418820c2)] ?_
  decide +kernel

theorem step90584 : Forces 17 181 15 [1,3,0,12,0,10,0,9,0,0,8,14,0,6,5,2] [] Required := by
  refine priced 200 [(4,p 0x42835841ab3ac98941728e622414834618830c2),(6,p 0x42835841ab36c98941724e622414834618830c2),(1,p 0x42835841ab36c98941524e622394834618830c2),(4,p 0x42835841ab32c96941524e622394834518828c2),(1,p 0x2135ac2ea92941120e61a294824418820c2),(22,p 0xa92948739c18c6)] ?_
  decide +kernel

theorem step90585 : Forces 17 181 15 [1,3,0,12,0,10,0,9,0,0,8,0,14,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x21418b3ac96941728e622414834618830c2),(555,p 0x1d318b2eb94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step71701 : Forces 17 181 14 [1,3,0,12,0,10,0,9,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90579⟩, True.intro⟩, step90580⟩, True.intro⟩, step90581⟩, True.intro⟩, step90582⟩, step90583⟩, True.intro⟩, step90584⟩, step90585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53668 : Forces 17 181 13 [1,3,0,12,0,10,0,9,0,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71701
  decide +kernel

theorem step53669 : Forces 17 181 13 [1,3,0,0,12,10,0,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x861418b36c98941728e612729134618830c2),(1,p 0x861418b36c96941524e610728f34618830c2),(1,p 0x3ec98c5975494a088e730b1c318818c2),(2,p 0x3ac98c5975494a088e730b1c318818c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step53670 : Forces 17 181 13 [1,3,0,0,0,10,12,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x861418b3ac98940b49c524c4d134618830c2),(208,p 0x42e9ac5995ca4a04a4e3cd24418820c2),(208,p 0x42d98c5995ca4a04a4e3cd24418820c2),(834,p 0x1d64c62cba64a503491c318818c2),(833,p 0x2108)] ?_
  decide +kernel

theorem step90586 : Forces 17 181 15 [1,3,0,0,0,10,0,9,12,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629231482e51cc4cf34618830c2),(4,p 0x861418b3662922d482e51cc44f34618830c2),(12,p 0x861398b3662922d482a49cc44f34518828c2),(8,p 0x85b318b325a9229482641cc3cb24418820c2),(4,p 0x36c98c59729492239cc3491c318818c2),(2,p 0xd98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step90587 : Forces 17 181 15 [1,3,14,0,0,10,0,9,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052941ce7162108)] ?_
  decide +kernel

theorem step114141 : Forces 17 181 16 [1,3,0,14,0,10,0,9,12,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a41728e626394834618830c2),(4,p 0x430a0c59b314916a41728e622394834618830c2),(12,p 0x4309cc59b314916a41524e622394834518828c2),(8,p 0x42d98c5992d4914a41320e61e294824418820c2),(4,p 0x6d9318b2e5292447398314a1c318818c2),(2,p 0x1b318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step114142 : Forces 17 181 16 [1,3,15,14,0,10,0,9,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a50739c294a)] ?_
  decide +kernel

theorem step114143 : Forces 17 181 16 [1,3,0,14,15,10,0,9,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(486,p 0x2185062cd98a48c520b94730939439c834618830c2),(139,p 0x2185062cc98a48b520a92730839439c834618830c2),(347,p 0x10b6631664b52452904c839839ca24418820c2),(70,p 0x859318b2e5a9229482239cc24418820c2)] ?_
  decide +kernel

theorem step114144 : Forces 17 181 16 [1,3,0,14,0,10,15,9,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x2185062cd98a48c5205a8e294626414834618830c2),(555,p 0x85b318b2e5a9229481a294824418820c2)] ?_
  decide +kernel

theorem step114145 : Forces 17 181 16 [1,3,0,14,0,10,0,9,12,15,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c6b14318918c41728e622414834618830c2),(555,p 0x85b318b18c51320e61a314824418820c2)] ?_
  decide +kernel

theorem step144773 : Forces 17 181 17 [1,3,0,14,0,10,0,9,12,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a41728e626394834618830c2),(4,p 0x2141ac20d59b314916a41728e622394834618830c2),(12,p 0x2141ac1cd59b314916a41524e622394834518828c2),(8,p 0x109ad6192d4914a41320e61e294824418820c2),(4,p 0x35ad2e5292447398314a1c318818c2),(2,p 0x35ad14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step144774 : Forces 17 181 17 [1,3,16,14,0,10,0,9,12,0,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a50739c294a)] ?_
  decide +kernel

theorem step144775 : Forces 17 181 17 [1,3,0,14,16,10,0,9,12,0,8,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d6106acd98a48c520b94730939439c834618830c2)] ?_
  decide +kernel

theorem step167414 : Forces 17 181 18 [1,3,0,14,0,10,16,9,12,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step167415 : Forces 17 181 18 [1,3,17,14,0,10,16,9,12,0,8,15,0,6,5,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step167416 : Forces 17 181 18 [1,3,0,14,17,10,16,9,12,0,8,15,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2),(1,p 0x2141ac20d599314916a40b51c528c34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step167417 : Forces 17 181 18 [1,3,0,14,0,10,16,9,12,17,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step167418 : Forces 17 181 18 [1,3,0,14,0,10,16,9,12,0,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step144776 : Forces 17 181 17 [1,3,0,14,0,10,16,9,12,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167415⟩, True.intro⟩, step167416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167417⟩, True.intro⟩, True.intro⟩, step167418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144777 : Forces 17 181 17 [1,3,0,14,0,10,0,9,12,16,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x42835841ab1ad51728e622394834618830c2),(370,p 0x1ad68739c294a1c318818c2)] ?_
  decide +kernel

theorem step144778 : Forces 17 181 17 [1,3,0,14,0,10,0,9,12,0,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b314918a41728e626394834618830c2),(4,p 0x1b314916a41728e622394834618830c2),(12,p 0x1b314916a41524e622394834518828c2),(8,p 0x192d4914a41320e61e294824418820c2),(4,p 0x2e5292447398314a1c318818c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step114146 : Forces 17 181 16 [1,3,0,14,0,10,0,9,12,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step144773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144774⟩, True.intro⟩, step144775⟩, True.intro⟩, step144776⟩, True.intro⟩, True.intro⟩, step144777⟩, True.intro⟩, True.intro⟩, step144778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114147 : Forces 17 181 16 [1,3,0,14,0,10,0,9,12,0,8,0,15,6,5,2] [] Required := by
  refine collision 7 9 12 14 21 ?_
  decide +kernel

theorem step90588 : Forces 17 181 15 [1,3,0,14,0,10,0,9,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114142⟩, True.intro⟩, step114143⟩, True.intro⟩, step114144⟩, True.intro⟩, True.intro⟩, step114145⟩, True.intro⟩, step114146⟩, step114147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90589 : Forces 17 181 15 [1,3,0,0,14,10,0,9,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(645,p 0x430a0c59b314918a41728e612728f34618830c2),(215,p 0x42d98c5972d4914a41320e60e728d24418820c2),(215,p 0x3a63182d4a0e73891c318818c2),(108,p 0x366318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step90590 : Forces 17 181 15 [1,3,0,0,0,10,14,9,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x430a0c59b314918a40b51c528c4d134618830c2),(416,p 0x10ba6b1664b52452903cd24418820c2),(139,p 0x10b6631664b52452903cb24418820c2),(139,p 0x759318b2e52923491c318818c2),(278,p 0x1d64c62c5a943491c318818c2),(139,p 0x1b64c62c5a943491c318818c2)] ?_
  decide +kernel

theorem step90591 : Forces 17 181 15 [1,3,0,0,0,10,0,9,12,14,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x430a0c58e628631231882e51cc4cf34618830c2),(513,p 0x10b66316318a2641cc3cd24418820c2),(256,p 0x6cc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step90592 : Forces 17 181 15 [1,3,0,0,0,10,0,9,12,0,8,14,0,6,5,2] [] Required := by
  refine priced 10001 [(645,p 0x42835841ab36629231482e51cc4cf34618830c2),(144,p 0x42735835ab325a9229482641cc34b24418820c2),(71,p 0x1cd69729492239cc3491c318818c2),(72,p 0x735a2d4a2239cc2c91c318818c2),(72,p 0x6b5a2d4a2239cc2c91c318818c2),(250,p 0x1ad68a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step90593 : Forces 17 181 15 [1,3,0,0,0,10,0,9,12,0,8,0,14,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x21418b3662922d482e51cc44f34618830c2),(666,p 0xc98c59729492239cc3491c318818c2)] ?_
  decide +kernel

theorem step71702 : Forces 17 181 14 [1,3,0,0,0,10,0,9,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90587⟩, step90588⟩, step90589⟩, True.intro⟩, step90590⟩, True.intro⟩, True.intro⟩, step90591⟩, True.intro⟩, step90592⟩, step90593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53671 : Forces 17 181 13 [1,3,0,0,0,10,0,9,12,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71702
  decide +kernel

theorem step90594 : Forces 17 181 15 [1,3,0,0,0,10,0,9,0,12,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282e51cc4cf34618830c2),(4,p 0x861418b1ac5192d282e51cc44f34618830c2),(12,p 0x861398b1ac5192d282a49cc44f34518828c2),(8,p 0x85b318b18c51729282641cc3cb24418820c2),(4,p 0xdb2631629292239cc3491c318818c2),(2,p 0xd98c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step90595 : Forces 17 181 15 [1,3,14,0,0,10,0,9,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a521ce7162108)] ?_
  decide +kernel

theorem step114148 : Forces 17 181 16 [1,3,0,14,0,10,0,9,0,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e626394834618830c2),(4,p 0x430a0c58d628c96941728e622394834618830c2),(12,p 0x4309cc58d628c96941524e622394834518828c2),(8,p 0x42d98c58c628b94941320e61e294824418820c2),(4,p 0x1b64c62c5252447398314a1c318818c2),(2,p 0x1b318c12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step114149 : Forces 17 181 16 [1,3,15,14,0,10,0,9,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c294a)] ?_
  decide +kernel

theorem step114150 : Forces 17 181 16 [1,3,0,14,15,10,0,9,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2185062c731464c4a0b94730939441c834618830c2),(513,p 0x10b66316318a2e525044839839ca24418820c2),(256,p 0xd98c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step144779 : Forces 17 181 17 [1,3,0,14,0,10,15,9,0,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step144780 : Forces 17 181 17 [1,3,16,14,0,10,15,9,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step144781 : Forces 17 181 17 [1,3,0,14,16,10,15,9,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x430a0c58e628c98940b49c524c34618830c2),(476,p 0x216cc62c63145ca4a04a4e24418820c2),(159,p 0x10b66316318a2e525024418820c2),(159,p 0x1b64c62c4a521c318818c2)] ?_
  decide +kernel

theorem step144782 : Forces 17 181 17 [1,3,0,14,0,10,15,9,16,12,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step144783 : Forces 17 181 17 [1,3,0,14,0,10,15,9,0,12,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step144784 : Forces 17 181 17 [1,3,0,14,0,10,15,9,0,12,8,0,16,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x3a6b16318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step114151 : Forces 17 181 16 [1,3,0,14,0,10,15,9,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144780⟩, True.intro⟩, step144781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144782⟩, True.intro⟩, True.intro⟩, step144783⟩, step144784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114152 : Forces 17 181 16 [1,3,0,14,0,10,0,9,15,12,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c6b14318918c41728e622414834618830c2),(555,p 0x85b318b18c51320e61a314824418820c2)] ?_
  decide +kernel

theorem step114153 : Forces 17 181 16 [1,3,0,14,0,10,0,9,0,12,8,15,0,6,5,2] [] Required := by
  refine priced 5002 [(345,p 0x2141ac20d58e6a8c98941728e622414834618830c2),(172,p 0x35ad12948739c294a1c318818c2),(345,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step114154 : Forces 17 181 16 [1,3,0,14,0,10,0,9,0,12,8,0,15,6,5,2] [] Required := by
  refine priced 50 [(2,p 0x10a0c590628c98941728e626414834618830c2),(1,p 0xe9ac58c628b96941320e61e314824418820c2),(5,p 0x64c62ca9294111ce61a294824318818c2)] ?_
  decide +kernel

theorem step90596 : Forces 17 181 15 [1,3,0,14,0,10,0,9,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114149⟩, True.intro⟩, step114150⟩, True.intro⟩, step114151⟩, True.intro⟩, step114152⟩, True.intro⟩, True.intro⟩, step114153⟩, step114154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114155 : Forces 17 181 16 [1,3,0,0,14,10,0,9,0,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step114156 : Forces 17 181 16 [1,3,15,0,14,10,0,9,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step114157 : Forces 17 181 16 [1,3,0,15,14,10,0,9,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2185062c731464c4a0b94730939441c834618830c2),(513,p 0x10b66316318a2e525044839839ca24418820c2),(256,p 0xd98c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step114158 : Forces 17 181 16 [1,3,0,0,14,10,15,9,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step114159 : Forces 17 181 16 [1,3,0,0,14,10,0,9,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step114160 : Forces 17 181 16 [1,3,0,0,14,10,0,9,0,12,8,15,0,6,5,2] [] Required := by
  refine priced 10004 [(222,p 0x2141ac20d5906a8c98941728e612729134618830c2),(445,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(666,p 0x6b5a25290e73891c318818c2),(445,p 0x739c2108)] ?_
  decide +kernel

theorem step114161 : Forces 17 181 16 [1,3,0,0,14,10,0,9,0,12,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0c58e628c96941724e610728f34618830c2),(666,p 0x63185494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step90597 : Forces 17 181 15 [1,3,0,0,14,10,0,9,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114156⟩, step114157⟩, True.intro⟩, True.intro⟩, step114158⟩, True.intro⟩, step114159⟩, True.intro⟩, True.intro⟩, step114160⟩, step114161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114162 : Forces 17 181 16 [1,3,0,0,0,10,14,9,0,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49c524c4cf34618830c2),(4,p 0x430a0c58d628c96940b49c524c44f34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c44f34518828c2),(8,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(4,p 0x1b64c62c52523491c318818c2),(2,p 0x6cc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step114163 : Forces 17 181 16 [1,3,15,0,0,10,14,9,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182529162108)] ?_
  decide +kernel

theorem step144785 : Forces 17 181 17 [1,3,0,15,0,10,14,9,0,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step144786 : Forces 17 181 17 [1,3,16,15,0,10,14,9,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step144787 : Forces 17 181 17 [1,3,0,15,16,10,14,9,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x861418b1cc519312816938a4984a4a34618830c2),(476,p 0x216cc62c63145ca4a04a4e24418820c2),(477,p 0x1d64c62c4a521c318818c2)] ?_
  decide +kernel

theorem step144788 : Forces 17 181 17 [1,3,0,15,0,10,14,9,16,12,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x430a0c58e6286312318826394834618830c2),(833,p 0x10b66316318a1e314824418820c2)] ?_
  decide +kernel

theorem step144789 : Forces 17 181 17 [1,3,0,15,0,10,14,9,0,12,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144790 : Forces 17 181 17 [1,3,0,15,0,10,14,9,0,12,8,0,16,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x3a6b16318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step114164 : Forces 17 181 16 [1,3,0,15,0,10,14,9,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144786⟩, True.intro⟩, step144787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144788⟩, True.intro⟩, True.intro⟩, step144789⟩, step144790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114165 : Forces 17 181 16 [1,3,0,0,15,10,14,9,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(492,p 0x2185062c731464c4a05a4e292612929134618830c2),(164,p 0x85b318b18c517292812938d24418820c2),(164,p 0x2164c62ca92940b24318818c2),(819,p 0x1d64c62c99294091c318818c2)] ?_
  decide +kernel

theorem step114166 : Forces 17 181 16 [1,3,0,0,0,10,14,9,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step114167 : Forces 17 181 16 [1,3,0,0,0,10,14,9,0,12,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step114168 : Forces 17 181 16 [1,3,0,0,0,10,14,9,0,12,8,0,15,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x10a0c590628d98940b49c5a4c4d134618830c2),(667,p 0x19318b2a4a5034b1c318818c2),(1333,p 0x64c62c52523491c318818c2)] ?_
  decide +kernel

theorem step90598 : Forces 17 181 15 [1,3,0,0,0,10,14,9,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114163⟩, step114164⟩, step114165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114166⟩, True.intro⟩, True.intro⟩, step114167⟩, step114168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90599 : Forces 17 181 15 [1,3,0,0,0,10,0,9,14,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(25,p 0x430a0c5906286b1231882e59cc55134618830c2),(153,p 0x430a0c58f628631231882e59cc4d134618830c2),(305,p 0x430a0c58e628631231882e51cc44f34618830c2),(535,p 0x10b66316318a2641cc3cd24418820c2),(51,p 0x6d9318b2239cc3491c318818c2),(280,p 0x6cc63039ce3491c318818c2)] ?_
  decide +kernel

theorem step90600 : Forces 17 181 15 [1,3,0,0,0,10,0,9,0,12,8,14,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x42835841ab1ed51931282e51cc44f34618830c2),(333,p 0x94a439ce2c91c318818c2),(1000,p 0x12948739c59218c6)] ?_
  decide +kernel

theorem step90601 : Forces 17 181 15 [1,3,0,0,0,10,0,9,0,12,8,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71703 : Forces 17 181 14 [1,3,0,0,0,10,0,9,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90595⟩, step90596⟩, step90597⟩, True.intro⟩, step90598⟩, True.intro⟩, step90599⟩, True.intro⟩, True.intro⟩, step90600⟩, step90601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53672 : Forces 17 181 13 [1,3,0,0,0,10,0,9,0,12,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71703
  decide +kernel

theorem step53673 : Forces 17 181 13 [1,3,0,0,0,10,0,9,0,0,8,12,0,6,5,2] [] Required := by
  refine priced 10002 [(66,p 0x8506b0835675931282e51cc4d134618830c2),(304,p 0x8506b0835675931282e51cc45134618830c2),(67,p 0x8506b083566d931282e51cc44f34618830c2),(251,p 0x8506b083566d931282a49cc44f34618830c2),(13,p 0x8506b0735665729282649cc3cd24418820c2),(556,p 0x6b5a5d325282239cc2c91c318818c2),(53,p 0x12948739c2108)] ?_
  decide +kernel

theorem step53674 : Forces 17 181 13 [1,3,0,0,0,10,0,9,0,0,8,0,12,6,5,2] [] Required := by
  refine priced 9998 [(652,p 0x4283166d92d282e51cc44f34618830c2),(218,p 0x3663165d525282239cc34b24318818c2),(217,p 0x3663165d525282239cc3491c318818c2),(217,p 0x63185d525282239cc3491c318818c2),(218,p 0x5494a42108)] ?_
  decide +kernel

theorem step28842 : Forces 17 181 12 [1,3,0,0,0,10,0,9,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53667⟩, step53668⟩, step53669⟩, True.intro⟩, step53670⟩, True.intro⟩, step53671⟩, step53672⟩, True.intro⟩, step53673⟩, step53674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12037 : Forces 17 181 11 [1,3,0,0,0,10,0,9,0,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28842
  decide +kernel

end Pure17L181
