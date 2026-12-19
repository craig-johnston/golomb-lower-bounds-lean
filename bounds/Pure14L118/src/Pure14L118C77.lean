import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2600 : Forces 14 118 8 [1,0,4,0,0,0,0,0,0,6,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d755344f1883162882),(2,p 0x366ad45554d13cd1083122082),(2,p 0x1ab5934d13cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2601 : Forces 14 118 8 [1,7,4,0,0,0,0,0,0,6,0,2,3] [] Required := by
  refine priced 10003 [(455,p 0x1b356a36aaa89e68c41852082902),(227,p 0x1b356a32aa689e68a41842082102),(454,p 0x1b356a2aaa689e68841842082102),(228,p 0x1b356a2aaa689e58841842082102),(909,p 0x9a279a294a),(454,p 0x2279a294a),(228,p 0x318c)] ?_
  decide +kernel

theorem step2602 : Forces 14 118 8 [1,0,4,7,0,0,0,0,0,6,0,2,3] [] Required := by
  refine priced 10000 [(481,p 0x1b356a36baa9a2394818a3162882),(288,p 0x1b356a2aaa689e314814a3122082),(385,p 0xd9ab51555344f18a4122082),(288,p 0x1ab5954d13cd14a4122082),(96,p 0x6ad64d344f18a50e1882)] ?_
  decide +kernel

theorem step2603 : Forces 14 118 8 [1,0,4,0,7,0,0,0,0,6,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x1b356a36aaa990628d1883162882),(417,p 0x1b356a2aaa288e628b14830e1882),(417,p 0x44f18c60e1882)] ?_
  decide +kernel

theorem step6205 : Forces 14 118 9 [1,0,4,0,0,7,0,0,0,6,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f1883162882),(2,p 0x1b356a2aaa641cc3cd1083122082),(2,p 0xd5ac9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6206 : Forces 14 118 9 [1,8,4,0,0,7,0,0,0,6,0,2,3] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b55524e62268c41852082902),(666,p 0xd9ab51555120e61e58841842082102),(667,p 0x1344739c294a)] ?_
  decide +kernel

theorem step6207 : Forces 14 118 9 [1,0,4,8,0,7,0,0,0,6,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394818a3162882),(1,p 0x6cd5a8aaa990730f18a4122082)] ?_
  decide +kernel

theorem step6208 : Forces 14 118 9 [1,0,4,0,8,7,0,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(385,p 0xd9ab51b6d528e612728f1c831a3082),(256,p 0xd9ab51b55524e610728d1883162882),(128,p 0xd9ab51555120e610728d1483122082),(385,p 0xd9ab5154d120e60e728b10830e1882)] ?_
  decide +kernel

theorem step6209 : Forces 14 118 9 [1,0,4,0,0,7,8,0,0,6,0,2,3] [] Required := by
  refine priced 10001 [(345,p 0xd9ab51b54a41c520c44f1883162882),(345,p 0xd9ab51b54a41c4a0c44f1883162882),(344,p 0xd9ab51554941c420c3cb1083122082),(345,p 0xd98b5154c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step6210 : Forces 14 118 9 [1,0,4,0,0,7,0,8,0,6,0,2,3] [] Required := by
  refine priced 9996 [(185,p 0xd9ab51b35282a51cc4cf1c831a3082),(185,p 0xd9ab51b35282a51cc4cf18831a3082),(741,p 0xd9ab51529282641cc3cb1483122082),(185,p 0xd9ab51529282241cc3cb10830e1882),(185,p 0x14a50a1082)] ?_
  decide +kernel

theorem step6211 : Forces 14 118 9 [1,0,4,0,0,7,0,0,8,6,0,2,3] [] Required := by
  refine priced 10004 [(127,p 0xd9ab50d5a4daa51cc4cf1c831a3082),(506,p 0xd9ab50d5a4baa49cc44f1883162882),(380,p 0xd9ab50d5a4aaa49cc3cd1483122082),(126,p 0x89e39cc14a50e1882)] ?_
  decide +kernel

theorem step6212 : Forces 14 118 9 [1,0,4,0,0,7,0,0,0,6,8,2,3] [] Required := by
  refine priced 58 [(4,p 0x36baa49cc44f1883162882),(2,p 0x2aaa641cc3cd1083122082),(2,p 0x9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2604 : Forces 14 118 8 [1,0,4,0,0,7,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step6205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6206⟩, True.intro⟩, step6207⟩, step6208⟩, True.intro⟩, step6209⟩, step6210⟩, step6211⟩, True.intro⟩, step6212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2605 : Forces 14 118 8 [1,0,4,0,0,0,7,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(682,p 0x1b356a36a94839344d1883162882),(454,p 0x1b356a2aa9283913cb1483122082),(228,p 0x1b316a2a99083913c910830e1882),(227,p 0x990840f14a50e1882)] ?_
  decide +kernel

theorem step2606 : Forces 14 118 8 [1,0,4,0,0,0,0,7,0,6,0,2,3] [] Required := by
  refine priced 10004 [(249,p 0x1b356a366a505554cf1c831a3082),(139,p 0x1b356a36625055344d1883162882),(795,p 0x1b356a2a52504d13cb1483122082),(119,p 0x1b356a2a52504513cb10830e1882),(149,p 0x4a523cd14a50e1882),(279,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step2607 : Forces 14 118 8 [1,0,4,0,0,0,0,0,7,6,0,2,3] [] Required := by
  refine priced 10004 [(145,p 0x1b356a1ab49b5554cf1883162882),(578,p 0x1b356a1ab49755344f1883162882),(144,p 0x1b356a1ab49755344d1883162882),(116,p 0x1b356a1ab4954d13cb1083122082),(29,p 0x99e398c10840e1882),(433,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step2608 : Forces 14 118 8 [1,0,4,0,0,0,0,0,0,6,7,2,3] [] Required := by
  refine priced 58 [(4,p 0x6d755344f1883162882),(2,p 0x5554d13cd1083122082),(2,p 0x134d13cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1378 : Forces 14 118 7 [1,0,4,0,0,0,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step2600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2601⟩, True.intro⟩, step2602⟩, step2603⟩, step2604⟩, step2605⟩, step2606⟩, step2607⟩, True.intro⟩, step2608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1379 : Forces 14 118 7 [1,0,4,0,0,0,0,0,0,0,6,2,3] [] Required := by
  refine priced 10000 [(714,p 0x1b6d755344f1883162882),(893,p 0x174d344f34910830e1882),(179,p 0x174d13cd2c910830e1882)] ?_
  decide +kernel

theorem step1380 : Forces 14 118 7 [1,0,0,4,0,0,0,0,0,0,0,2,3] [6] Required := by
  refine priced 58 [(4,p 0x6db6d75534472906962882),(2,p 0x6db5554d13c62904922082),(2,p 0x1b5534d13c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6213 : Forces 14 118 9 [1,6,0,4,0,0,0,0,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x36db6baa9a2394834518828c2),(2,p 0x36daaaa689e314824418820c2),(2,p 0xdaa9a689e314a1c318818c2)] ?_
  decide +kernel

theorem step6214 : Forces 14 118 9 [1,6,8,4,0,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 10002 [(30,p 0x1b6db6d55531ca40e51862883142),(31,p 0x1b6db5d55531ca40e51862883142),(427,p 0x1b6db5554d118a40c51852882942),(183,p 0x1b6d95534d118a40c51852882942),(183,p 0x6db5554d14452902946),(122,p 0x6db5554d13c52902946),(365,p 0xdaeaa689e314a),(244,p 0xdaaaa689e314a),(61,p 0x2a9a279a294a)] ?_
  decide +kernel

theorem step6215 : Forces 14 118 9 [1,6,0,4,8,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(690,p 0x1b6db5d54c8314398834518828c2),(344,p 0x1b6d755344831439882c518828c2),(345,p 0x316b2689e318c)] ?_
  decide +kernel

end Pure14L118
