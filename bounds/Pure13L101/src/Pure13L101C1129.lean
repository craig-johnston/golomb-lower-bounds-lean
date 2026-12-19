import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35552 : Forces 13 101 9 [1,4,0,0,3,0,0,6,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb26292314826990628f2c518828c2),(1,p 0x65931492688e628d24418820c2),(1,p 0x19314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step35553 : Forces 13 101 9 [1,4,8,0,3,0,0,6,7,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step35554 : Forces 13 101 9 [1,4,0,8,3,0,0,6,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step35555 : Forces 13 101 9 [1,4,0,0,3,8,0,6,7,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314918a41524e612728f34518828c2),(1,p 0x64a52818c6),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step35556 : Forces 13 101 9 [1,4,0,0,3,0,8,6,7,0,0,2] [] Required := by
  refine priced 9997 [(476,p 0x659314918a40b51c992628f34518828c2),(476,p 0x659314918a40a51c992628f2c518828c2),(953,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step35557 : Forces 13 101 9 [1,4,0,0,3,0,0,6,7,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2)] ?_
  decide +kernel

theorem step75573 : Forces 13 101 10 [1,4,0,0,3,0,0,6,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step75574 : Forces 13 101 10 [1,4,9,0,3,0,0,6,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step75575 : Forces 13 101 10 [1,4,0,9,3,0,0,6,7,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step212164 : Forces 13 101 12 [1,4,0,0,3,9,0,6,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step418683 : Forces 13 101 15 [1,4,11,0,3,9,0,6,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step418684 : Forces 13 101 15 [1,4,11,14,3,9,0,6,7,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step418685 : Forces 13 101 15 [1,4,11,0,3,9,14,6,7,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40a51c78c41862082902),(1667,p 0x5294)] ?_
  decide +kernel

theorem step449922 : Forces 13 101 18 [1,4,11,0,3,9,0,6,7,14,8,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449923 : Forces 13 101 18 [1,4,11,17,3,9,0,6,7,14,8,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step449924 : Forces 13 101 18 [1,4,11,0,3,9,17,6,7,14,8,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step446728 : Forces 13 101 17 [1,4,11,0,3,9,0,6,7,14,8,2] [] Required := by
  refine splitGap ?_ step449922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449923⟩, True.intro⟩, True.intro⟩, step449924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438660 : Forces 13 101 16 [1,4,11,0,3,9,0,6,7,14,8,2] [] Required := by
  refine advance 0 3 ?_ step446728
  decide +kernel

theorem step418686 : Forces 13 101 15 [1,4,11,0,3,9,0,6,7,14,8,2] [] Required := by
  refine advance 1 3 ?_ step438660
  decide +kernel

theorem step377847 : Forces 13 101 14 [1,4,11,0,3,9,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step418683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418684⟩, True.intro⟩, True.intro⟩, step418685⟩, True.intro⟩, True.intro⟩, step418686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304792 : Forces 13 101 13 [1,4,11,0,3,9,0,6,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step377847
  decide +kernel

theorem step212165 : Forces 13 101 12 [1,4,11,0,3,9,0,6,7,0,8,2] [] Required := by
  refine advance 4 6 ?_ step304792
  decide +kernel

theorem step212166 : Forces 13 101 12 [1,4,0,11,3,9,0,6,7,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839441c834518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step212167 : Forces 13 101 12 [1,4,0,0,3,9,11,6,7,0,8,2] [] Required := by
  refine priced 11 [(1,p 0x326292314814a38f34518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step418687 : Forces 13 101 15 [1,4,0,0,3,9,0,6,7,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step418688 : Forces 13 101 15 [1,4,14,0,3,9,0,6,7,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step418689 : Forces 13 101 15 [1,4,0,14,3,9,0,6,7,11,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step418690 : Forces 13 101 15 [1,4,0,0,3,9,14,6,7,11,8,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step377848 : Forces 13 101 14 [1,4,0,0,3,9,0,6,7,11,8,2] [] Required := by
  refine splitGap ?_ step418687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418688⟩, step418689⟩, True.intro⟩, True.intro⟩, step418690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304793 : Forces 13 101 13 [1,4,0,0,3,9,0,6,7,11,8,2] [] Required := by
  refine advance 7 9 ?_ step377848
  decide +kernel

theorem step212168 : Forces 13 101 12 [1,4,0,0,3,9,0,6,7,11,8,2] [] Required := by
  refine advance 4 6 ?_ step304793
  decide +kernel

theorem step135510 : Forces 13 101 11 [1,4,0,0,3,9,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step212164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212165⟩, step212166⟩, True.intro⟩, True.intro⟩, step212167⟩, True.intro⟩, True.intro⟩, step212168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75576 : Forces 13 101 10 [1,4,0,0,3,9,0,6,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135510
  decide +kernel

theorem step75577 : Forces 13 101 10 [1,4,0,0,3,0,9,6,7,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step75578 : Forces 13 101 10 [1,4,0,0,3,0,0,6,7,9,8,2] [] Required := by
  refine priced 10000 [(741,p 0x2a992628d2c518828c2),(370,p 0x26890628d2c518828c2),(741,p 0x318c)] ?_
  decide +kernel

theorem step35558 : Forces 13 101 9 [1,4,0,0,3,0,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step75573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75574⟩, step75575⟩, True.intro⟩, step75576⟩, step75577⟩, True.intro⟩, True.intro⟩, step75578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15861 : Forces 13 101 8 [1,4,0,0,3,0,0,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step35552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35553⟩, step35554⟩, True.intro⟩, step35555⟩, step35556⟩, True.intro⟩, True.intro⟩, step35557⟩, step35558⟩, True.intro⟩
  decide +kernel

theorem step35559 : Forces 13 101 9 [1,4,0,0,3,0,0,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step75579 : Forces 13 101 10 [1,4,8,0,3,0,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step75580 : Forces 13 101 10 [1,4,8,9,3,0,0,6,0,7,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step75581 : Forces 13 101 10 [1,4,8,0,3,9,0,6,0,7,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step135511 : Forces 13 101 11 [1,4,8,0,3,0,9,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step135512 : Forces 13 101 11 [1,4,8,10,3,0,9,6,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step135513 : Forces 13 101 11 [1,4,8,0,3,10,9,6,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step135514 : Forces 13 101 11 [1,4,8,0,3,0,9,6,10,7,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step135515 : Forces 13 101 11 [1,4,8,0,3,0,9,6,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step75582 : Forces 13 101 10 [1,4,8,0,3,0,9,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step135511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135512⟩, True.intro⟩, step135513⟩, True.intro⟩, True.intro⟩, step135514⟩, True.intro⟩, step135515⟩, True.intro⟩
  decide +kernel

theorem step75583 : Forces 13 101 10 [1,4,8,0,3,0,0,6,9,7,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(278,p 0xc5ac89a318a),(278,p 0xc5ac79a318a),(277,p 0x79a318a),(278,p 0x1a318a)] ?_
  decide +kernel

theorem step135516 : Forces 13 101 11 [1,4,8,0,3,0,0,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831478a41852082902),(1,p 0xc92941344731468841842082102),(1,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step135517 : Forces 13 101 11 [1,4,8,10,3,0,0,6,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step135518 : Forces 13 101 11 [1,4,8,0,3,10,0,6,0,7,9,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step135519 : Forces 13 101 11 [1,4,8,0,3,0,10,6,0,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step135520 : Forces 13 101 11 [1,4,8,0,3,0,0,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step75584 : Forces 13 101 10 [1,4,8,0,3,0,0,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step135516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135517⟩, True.intro⟩, step135518⟩, step135519⟩, True.intro⟩, step135520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35560 : Forces 13 101 9 [1,4,8,0,3,0,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step75579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75580⟩, True.intro⟩, step75581⟩, step75582⟩, True.intro⟩, step75583⟩, True.intro⟩, step75584⟩, True.intro⟩
  decide +kernel

theorem step35561 : Forces 13 101 9 [1,4,0,8,3,0,0,6,0,7,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c989415448314418834518828c2),(527,p 0x64c5a8c98941344831439882c518828c2),(526,p 0x316b1e318c)] ?_
  decide +kernel

theorem step75585 : Forces 13 101 10 [1,4,0,0,3,8,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step135521 : Forces 13 101 11 [1,4,9,0,3,8,0,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step135522 : Forces 13 101 11 [1,4,9,10,3,8,0,6,0,7,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step135523 : Forces 13 101 11 [1,4,9,0,3,8,10,6,0,7,0,2] [] Required := by
  refine priced 100 [(3,p 0x19316a326250292714930949488e41862083102),(2,p 0x19316a2a52502527162106),(15,p 0xc98b5152528162106),(2,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step135524 : Forces 13 101 11 [1,4,9,0,3,8,0,6,10,7,0,2] [] Required := by
  refine priced 10000 [(455,p 0x19316a18b48c5a0a92730939468c41862083102),(454,p 0x19316a18b48c5a0a92730839468c41852082902),(1364,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step438661 : Forces 13 101 16 [1,4,9,0,3,8,0,6,0,7,10,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step438662 : Forces 13 101 16 [1,4,9,15,3,8,0,6,0,7,10,2] [] Required := by
  refine priced 7 [(1,p 0x325a5044839841ca)] ?_
  decide +kernel

theorem step446729 : Forces 13 101 17 [1,4,9,0,3,8,15,6,0,7,10,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step446730 : Forces 13 101 17 [1,4,9,16,3,8,15,6,0,7,10,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step446731 : Forces 13 101 17 [1,4,9,0,3,8,15,6,16,7,10,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step438663 : Forces 13 101 16 [1,4,9,0,3,8,15,6,0,7,10,2] [] Required := by
  refine splitGap ?_ step446729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446732 : Forces 13 101 17 [1,4,9,0,3,8,0,6,15,7,10,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step446733 : Forces 13 101 17 [1,4,9,16,3,8,0,6,15,7,10,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step446734 : Forces 13 101 17 [1,4,9,0,3,8,16,6,15,7,10,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step438664 : Forces 13 101 16 [1,4,9,0,3,8,0,6,15,7,10,2] [] Required := by
  refine splitGap ?_ step446732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446733⟩, True.intro⟩, True.intro⟩, step446734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418691 : Forces 13 101 15 [1,4,9,0,3,8,0,6,0,7,10,2] [] Required := by
  refine splitGap ?_ step438661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438662⟩, True.intro⟩, True.intro⟩, step438663⟩, True.intro⟩, step438664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377849 : Forces 13 101 14 [1,4,9,0,3,8,0,6,0,7,10,2] [] Required := by
  refine advance 0 3 ?_ step418691
  decide +kernel

theorem step304794 : Forces 13 101 13 [1,4,9,0,3,8,0,6,0,7,10,2] [] Required := by
  refine advance 1 3 ?_ step377849
  decide +kernel

theorem step212169 : Forces 13 101 12 [1,4,9,0,3,8,0,6,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step304794
  decide +kernel

theorem step135525 : Forces 13 101 11 [1,4,9,0,3,8,0,6,0,7,10,2] [] Required := by
  refine advance 4 6 ?_ step212169
  decide +kernel

theorem step75586 : Forces 13 101 10 [1,4,9,0,3,8,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step135521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135522⟩, True.intro⟩, True.intro⟩, step135523⟩, True.intro⟩, step135524⟩, True.intro⟩, step135525⟩, True.intro⟩
  decide +kernel

theorem step75587 : Forces 13 101 10 [1,4,0,9,3,8,0,6,0,7,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step75588 : Forces 13 101 10 [1,4,0,0,3,8,9,6,0,7,0,2] [] Required := by
  refine priced 10005 [(161,p 0x3262d464c4a0624e29261492913c618830c2),(162,p 0x3262d464c4a0524e292612929134618830c2),(1774,p 0x64c5a8a92940d1c318818c2)] ?_
  decide +kernel

theorem step135526 : Forces 13 101 11 [1,4,0,0,3,8,0,6,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step135527 : Forces 13 101 11 [1,4,10,0,3,8,0,6,9,7,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step135528 : Forces 13 101 11 [1,4,0,10,3,8,0,6,9,7,0,2] [] Required := by
  refine priced 9997 [(714,p 0x19316a18b48c5a0a94730939439c834618830c2),(357,p 0x64c5a85ad244739839ca1c318818c2),(358,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step135529 : Forces 13 101 11 [1,4,0,0,3,8,10,6,9,7,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step377850 : Forces 13 101 14 [1,4,0,0,3,8,0,6,9,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step377851 : Forces 13 101 14 [1,4,13,0,3,8,0,6,9,7,10,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step377852 : Forces 13 101 14 [1,4,0,13,3,8,0,6,9,7,10,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step377853 : Forces 13 101 14 [1,4,0,0,3,8,13,6,9,7,10,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step304795 : Forces 13 101 13 [1,4,0,0,3,8,0,6,9,7,10,2] [] Required := by
  refine splitGap ?_ step377850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377851⟩, step377852⟩, True.intro⟩, True.intro⟩, step377853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212170 : Forces 13 101 12 [1,4,0,0,3,8,0,6,9,7,10,2] [] Required := by
  refine advance 10 12 ?_ step304795
  decide +kernel

theorem step135530 : Forces 13 101 11 [1,4,0,0,3,8,0,6,9,7,10,2] [] Required := by
  refine advance 4 6 ?_ step212170
  decide +kernel

theorem step75589 : Forces 13 101 10 [1,4,0,0,3,8,0,6,9,7,0,2] [] Required := by
  refine splitGap ?_ step135526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135527⟩, step135528⟩, True.intro⟩, True.intro⟩, step135529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135530⟩, True.intro⟩
  decide +kernel

theorem step75590 : Forces 13 101 10 [1,4,0,0,3,8,0,6,0,7,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step35562 : Forces 13 101 9 [1,4,0,0,3,8,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step75585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75586⟩, step75587⟩, True.intro⟩, True.intro⟩, step75588⟩, True.intro⟩, step75589⟩, True.intro⟩, step75590⟩, True.intro⟩
  decide +kernel

theorem step75591 : Forces 13 101 10 [1,4,0,0,3,0,8,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step75592 : Forces 13 101 10 [1,4,9,0,3,0,8,6,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step75593 : Forces 13 101 10 [1,4,0,9,3,0,8,6,0,7,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step75594 : Forces 13 101 10 [1,4,0,0,3,9,8,6,0,7,0,2] [] Required := by
  refine priced 10005 [(161,p 0x3262d464c4a0624e29261492913c618830c2),(162,p 0x3262d464c4a0524e292612929134618830c2),(1774,p 0x64c5a8a92940d1c318818c2)] ?_
  decide +kernel

theorem step75595 : Forces 13 101 10 [1,4,0,0,3,0,8,6,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step135531 : Forces 13 101 11 [1,4,0,0,3,0,8,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step135532 : Forces 13 101 11 [1,4,10,0,3,0,8,6,0,7,9,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step304796 : Forces 13 101 13 [1,4,0,10,3,0,8,6,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step304797 : Forces 13 101 13 [1,4,12,10,3,0,8,6,0,7,9,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step449925 : Forces 13 101 18 [1,4,0,10,3,12,8,6,0,7,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449926 : Forces 13 101 18 [1,4,17,10,3,12,8,6,0,7,9,2] [] Required := by
  refine priced 7 [(1,p 0x64a4a04a4e)] ?_
  decide +kernel

theorem step449927 : Forces 13 101 18 [1,4,0,10,3,12,8,6,17,7,9,2] [] Required := by
  refine collision 3 7 8 11 33 ?_
  decide +kernel

theorem step446735 : Forces 13 101 17 [1,4,0,10,3,12,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step449925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438665 : Forces 13 101 16 [1,4,0,10,3,12,8,6,0,7,9,2] [] Required := by
  refine advance 9 11 ?_ step446735
  decide +kernel

theorem step418692 : Forces 13 101 15 [1,4,0,10,3,12,8,6,0,7,9,2] [] Required := by
  refine advance 4 6 ?_ step438665
  decide +kernel

theorem step377854 : Forces 13 101 14 [1,4,0,10,3,12,8,6,0,7,9,2] [] Required := by
  refine advance 6 8 ?_ step418692
  decide +kernel

theorem step304798 : Forces 13 101 13 [1,4,0,10,3,12,8,6,0,7,9,2] [] Required := by
  refine advance 3 5 ?_ step377854
  decide +kernel

theorem step304799 : Forces 13 101 13 [1,4,0,10,3,0,8,6,12,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step212171 : Forces 13 101 12 [1,4,0,10,3,0,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step304796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304797⟩, True.intro⟩, True.intro⟩, step304798⟩, True.intro⟩, True.intro⟩, step304799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135533 : Forces 13 101 11 [1,4,0,10,3,0,8,6,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step212171
  decide +kernel

theorem step135534 : Forces 13 101 11 [1,4,0,0,3,10,8,6,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step135535 : Forces 13 101 11 [1,4,0,0,3,0,8,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step75596 : Forces 13 101 10 [1,4,0,0,3,0,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step135531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135532⟩, step135533⟩, True.intro⟩, step135534⟩, True.intro⟩, True.intro⟩, step135535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35563 : Forces 13 101 9 [1,4,0,0,3,0,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step75591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75592⟩, step75593⟩, True.intro⟩, step75594⟩, True.intro⟩, True.intro⟩, step75595⟩, True.intro⟩, step75596⟩, True.intro⟩
  decide +kernel

theorem step35564 : Forces 13 101 9 [1,4,0,0,3,0,0,6,8,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2)] ?_
  decide +kernel

theorem step75597 : Forces 13 101 10 [1,4,0,0,3,0,0,6,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step75598 : Forces 13 101 10 [1,4,9,0,3,0,0,6,0,7,8,2] [] Required := by
  refine priced 4 [(1,p 0xa9294113463142908),(1,p 0x1294913463142908)] ?_
  decide +kernel

theorem step212172 : Forces 13 101 12 [1,4,0,9,3,0,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step212173 : Forces 13 101 12 [1,4,11,9,3,0,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step377855 : Forces 13 101 14 [1,4,0,9,3,11,0,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step377856 : Forces 13 101 14 [1,4,13,9,3,11,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step446736 : Forces 13 101 17 [1,4,0,9,3,11,13,6,0,7,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446737 : Forces 13 101 17 [1,4,16,9,3,11,13,6,0,7,8,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step446738 : Forces 13 101 17 [1,4,0,9,3,11,13,6,16,7,8,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step438666 : Forces 13 101 16 [1,4,0,9,3,11,13,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step446736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418693 : Forces 13 101 15 [1,4,0,9,3,11,13,6,0,7,8,2] [] Required := by
  refine advance 9 11 ?_ step438666
  decide +kernel

theorem step377857 : Forces 13 101 14 [1,4,0,9,3,11,13,6,0,7,8,2] [] Required := by
  refine advance 4 6 ?_ step418693
  decide +kernel

theorem step446739 : Forces 13 101 17 [1,4,0,9,3,11,0,6,13,7,8,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step446740 : Forces 13 101 17 [1,4,16,9,3,11,0,6,13,7,8,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step446741 : Forces 13 101 17 [1,4,0,9,3,11,16,6,13,7,8,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step438667 : Forces 13 101 16 [1,4,0,9,3,11,0,6,13,7,8,2] [] Required := by
  refine splitGap ?_ step446739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418694 : Forces 13 101 15 [1,4,0,9,3,11,0,6,13,7,8,2] [] Required := by
  refine advance 9 11 ?_ step438667
  decide +kernel

theorem step377858 : Forces 13 101 14 [1,4,0,9,3,11,0,6,13,7,8,2] [] Required := by
  refine advance 4 6 ?_ step418694
  decide +kernel

theorem step304800 : Forces 13 101 13 [1,4,0,9,3,11,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step377855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377857⟩, True.intro⟩, step377858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212174 : Forces 13 101 12 [1,4,0,9,3,11,0,6,0,7,8,2] [] Required := by
  refine advance 3 5 ?_ step304800
  decide +kernel

theorem step212175 : Forces 13 101 12 [1,4,0,9,3,0,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step212176 : Forces 13 101 12 [1,4,0,9,3,0,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step135536 : Forces 13 101 11 [1,4,0,9,3,0,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step212172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212173⟩, True.intro⟩, True.intro⟩, step212174⟩, step212175⟩, True.intro⟩, step212176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75599 : Forces 13 101 10 [1,4,0,9,3,0,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step135536
  decide +kernel

theorem step212177 : Forces 13 101 12 [1,4,0,0,3,9,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step212178 : Forces 13 101 12 [1,4,11,0,3,9,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step377859 : Forces 13 101 14 [1,4,0,11,3,9,0,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step377860 : Forces 13 101 14 [1,4,13,11,3,9,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step446742 : Forces 13 101 17 [1,4,0,11,3,9,13,6,0,7,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446743 : Forces 13 101 17 [1,4,16,11,3,9,13,6,0,7,8,2] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step446744 : Forces 13 101 17 [1,4,0,11,3,9,13,6,16,7,8,2] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step438668 : Forces 13 101 16 [1,4,0,11,3,9,13,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step446742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418695 : Forces 13 101 15 [1,4,0,11,3,9,13,6,0,7,8,2] [] Required := by
  refine advance 9 11 ?_ step438668
  decide +kernel

theorem step377861 : Forces 13 101 14 [1,4,0,11,3,9,13,6,0,7,8,2] [] Required := by
  refine advance 3 5 ?_ step418695
  decide +kernel

theorem step446745 : Forces 13 101 17 [1,4,0,11,3,9,0,6,13,7,8,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step446746 : Forces 13 101 17 [1,4,16,11,3,9,0,6,13,7,8,2] [] Required := by
  refine collision 2 5 8 12 30 ?_
  decide +kernel

theorem step446747 : Forces 13 101 17 [1,4,0,11,3,9,16,6,13,7,8,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step438669 : Forces 13 101 16 [1,4,0,11,3,9,0,6,13,7,8,2] [] Required := by
  refine splitGap ?_ step446745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418696 : Forces 13 101 15 [1,4,0,11,3,9,0,6,13,7,8,2] [] Required := by
  refine advance 9 11 ?_ step438669
  decide +kernel

theorem step377862 : Forces 13 101 14 [1,4,0,11,3,9,0,6,13,7,8,2] [] Required := by
  refine advance 3 5 ?_ step418696
  decide +kernel

theorem step304801 : Forces 13 101 13 [1,4,0,11,3,9,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step377859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377861⟩, True.intro⟩, step377862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212179 : Forces 13 101 12 [1,4,0,11,3,9,0,6,0,7,8,2] [] Required := by
  refine advance 4 6 ?_ step304801
  decide +kernel

theorem step212180 : Forces 13 101 12 [1,4,0,0,3,9,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step212181 : Forces 13 101 12 [1,4,0,0,3,9,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step135537 : Forces 13 101 11 [1,4,0,0,3,9,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step212177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212178⟩, step212179⟩, True.intro⟩, True.intro⟩, step212180⟩, True.intro⟩, step212181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75600 : Forces 13 101 10 [1,4,0,0,3,9,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step135537
  decide +kernel

theorem step75601 : Forces 13 101 10 [1,4,0,0,3,0,9,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step75602 : Forces 13 101 10 [1,4,0,0,3,0,0,6,9,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step35565 : Forces 13 101 9 [1,4,0,0,3,0,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step75597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75598⟩, step75599⟩, True.intro⟩, step75600⟩, step75601⟩, True.intro⟩, step75602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15862 : Forces 13 101 8 [1,4,0,0,3,0,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step35559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35560⟩, step35561⟩, True.intro⟩, step35562⟩, step35563⟩, True.intro⟩, step35564⟩, True.intro⟩, step35565⟩, True.intro⟩
  decide +kernel

theorem step35566 : Forces 13 101 9 [1,4,0,0,3,0,0,6,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step135538 : Forces 13 101 11 [1,4,8,0,3,0,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step135539 : Forces 13 101 11 [1,4,8,10,3,0,0,6,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step135540 : Forces 13 101 11 [1,4,8,0,3,10,0,6,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step212182 : Forces 13 101 12 [1,4,8,0,3,0,10,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step212183 : Forces 13 101 12 [1,4,8,11,3,0,10,6,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step212184 : Forces 13 101 12 [1,4,8,0,3,11,10,6,0,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x5494a42908),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step418697 : Forces 13 101 15 [1,4,8,0,3,0,10,6,11,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step418698 : Forces 13 101 15 [1,4,8,14,3,0,10,6,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step418699 : Forces 13 101 15 [1,4,8,0,3,14,10,6,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step438670 : Forces 13 101 16 [1,4,8,0,3,0,10,6,11,14,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438671 : Forces 13 101 16 [1,4,8,15,3,0,10,6,11,14,7,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step438672 : Forces 13 101 16 [1,4,8,0,3,15,10,6,11,14,7,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step418700 : Forces 13 101 15 [1,4,8,0,3,0,10,6,11,14,7,2] [] Required := by
  refine splitGap ?_ step438670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438671⟩, True.intro⟩, step438672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377863 : Forces 13 101 14 [1,4,8,0,3,0,10,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step418697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418698⟩, True.intro⟩, step418699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304802 : Forces 13 101 13 [1,4,8,0,3,0,10,6,11,0,7,2] [] Required := by
  refine advance 0 3 ?_ step377863
  decide +kernel

theorem step212185 : Forces 13 101 12 [1,4,8,0,3,0,10,6,11,0,7,2] [] Required := by
  refine advance 1 3 ?_ step304802
  decide +kernel

theorem step418701 : Forces 13 101 15 [1,4,8,0,3,0,10,6,0,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step418702 : Forces 13 101 15 [1,4,8,14,3,0,10,6,0,11,7,2] [] Required := by
  refine priced 7 [(1,p 0x64a4a04a4e4483143188)] ?_
  decide +kernel

theorem step438673 : Forces 13 101 16 [1,4,8,0,3,14,10,6,0,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step438674 : Forces 13 101 16 [1,4,8,15,3,14,10,6,0,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step438675 : Forces 13 101 16 [1,4,8,0,3,14,10,6,15,11,7,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step418703 : Forces 13 101 15 [1,4,8,0,3,14,10,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step438673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418704 : Forces 13 101 15 [1,4,8,0,3,0,10,6,14,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step377864 : Forces 13 101 14 [1,4,8,0,3,0,10,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step418701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418702⟩, True.intro⟩, step418703⟩, True.intro⟩, True.intro⟩, step418704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304803 : Forces 13 101 13 [1,4,8,0,3,0,10,6,0,11,7,2] [] Required := by
  refine advance 0 3 ?_ step377864
  decide +kernel

theorem step212186 : Forces 13 101 12 [1,4,8,0,3,0,10,6,0,11,7,2] [] Required := by
  refine advance 1 3 ?_ step304803
  decide +kernel

theorem step135541 : Forces 13 101 11 [1,4,8,0,3,0,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step212182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212183⟩, True.intro⟩, step212184⟩, True.intro⟩, True.intro⟩, step212185⟩, step212186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212187 : Forces 13 101 12 [1,4,8,0,3,0,0,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step212188 : Forces 13 101 12 [1,4,8,11,3,0,0,6,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step212189 : Forces 13 101 12 [1,4,8,0,3,11,0,6,10,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x14a50739c2908),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step418705 : Forces 13 101 15 [1,4,8,0,3,0,11,6,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step418706 : Forces 13 101 15 [1,4,8,14,3,0,11,6,10,0,7,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step418707 : Forces 13 101 15 [1,4,8,0,3,14,11,6,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step438676 : Forces 13 101 16 [1,4,8,0,3,0,11,6,10,14,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438677 : Forces 13 101 16 [1,4,8,15,3,0,11,6,10,14,7,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step450935 : Forces 13 101 20 [1,4,8,0,3,15,11,6,10,14,7,2] [19] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450936 : Forces 13 101 20 [1,4,8,19,3,15,11,6,10,14,7,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step450678 : Forces 13 101 19 [1,4,8,0,3,15,11,6,10,14,7,2] [] Required := by
  refine splitGap ?_ step450935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449928 : Forces 13 101 18 [1,4,8,0,3,15,11,6,10,14,7,2] [] Required := by
  refine advance 4 6 ?_ step450678
  decide +kernel

theorem step446748 : Forces 13 101 17 [1,4,8,0,3,15,11,6,10,14,7,2] [] Required := by
  refine advance 6 8 ?_ step449928
  decide +kernel

theorem step438678 : Forces 13 101 16 [1,4,8,0,3,15,11,6,10,14,7,2] [] Required := by
  refine advance 7 9 ?_ step446748
  decide +kernel

theorem step418708 : Forces 13 101 15 [1,4,8,0,3,0,11,6,10,14,7,2] [] Required := by
  refine splitGap ?_ step438676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438677⟩, True.intro⟩, step438678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377865 : Forces 13 101 14 [1,4,8,0,3,0,11,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step418705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418706⟩, True.intro⟩, step418707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304804 : Forces 13 101 13 [1,4,8,0,3,0,11,6,10,0,7,2] [] Required := by
  refine advance 0 3 ?_ step377865
  decide +kernel

theorem step212190 : Forces 13 101 12 [1,4,8,0,3,0,11,6,10,0,7,2] [] Required := by
  refine advance 1 3 ?_ step304804
  decide +kernel

theorem step212191 : Forces 13 101 12 [1,4,8,0,3,0,0,6,10,11,7,2] [] Required := by
  refine priced 2 [(1,p 0x113463142908)] ?_
  decide +kernel

theorem step135542 : Forces 13 101 11 [1,4,8,0,3,0,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step212187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212188⟩, True.intro⟩, step212189⟩, step212190⟩, True.intro⟩, True.intro⟩, step212191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135543 : Forces 13 101 11 [1,4,8,0,3,0,0,6,0,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step75603 : Forces 13 101 10 [1,4,8,0,3,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step135538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135539⟩, True.intro⟩, step135540⟩, step135541⟩, True.intro⟩, step135542⟩, step135543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35567 : Forces 13 101 9 [1,4,8,0,3,0,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step75603
  decide +kernel

theorem step135544 : Forces 13 101 11 [1,4,0,8,3,0,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step135545 : Forces 13 101 11 [1,4,10,8,3,0,0,6,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step135546 : Forces 13 101 11 [1,4,0,8,3,10,0,6,0,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0992730839441c834618830c2),(1667,p 0x5494a439ce)] ?_
  decide +kernel

theorem step304805 : Forces 13 101 13 [1,4,0,8,3,0,10,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step304806 : Forces 13 101 13 [1,4,12,8,3,0,10,6,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step304807 : Forces 13 101 13 [1,4,0,8,3,12,10,6,0,0,7,2] [] Required := by
  refine priced 4999 [(345,p 0x32c98940a49c4a4c34518828c2),(172,p 0x1964a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step377866 : Forces 13 101 14 [1,4,0,8,3,0,10,6,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step377867 : Forces 13 101 14 [1,4,13,8,3,0,10,6,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step377868 : Forces 13 101 14 [1,4,0,8,3,13,10,6,12,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step418709 : Forces 13 101 15 [1,4,0,8,3,0,10,6,12,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418710 : Forces 13 101 15 [1,4,14,8,3,0,10,6,12,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step418711 : Forces 13 101 15 [1,4,0,8,3,14,10,6,12,13,7,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step377869 : Forces 13 101 14 [1,4,0,8,3,0,10,6,12,13,7,2] [] Required := by
  refine splitGap ?_ step418709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418710⟩, True.intro⟩, True.intro⟩, step418711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304808 : Forces 13 101 13 [1,4,0,8,3,0,10,6,12,0,7,2] [] Required := by
  refine splitGap ?_ step377866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377867⟩, True.intro⟩, True.intro⟩, step377868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377870 : Forces 13 101 14 [1,4,0,8,3,0,10,6,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step377871 : Forces 13 101 14 [1,4,13,8,3,0,10,6,0,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step377872 : Forces 13 101 14 [1,4,0,8,3,13,10,6,0,12,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step377873 : Forces 13 101 14 [1,4,0,8,3,0,10,6,13,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step304809 : Forces 13 101 13 [1,4,0,8,3,0,10,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step377870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377871⟩, True.intro⟩, True.intro⟩, step377872⟩, True.intro⟩, True.intro⟩, step377873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212192 : Forces 13 101 12 [1,4,0,8,3,0,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step304805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304806⟩, True.intro⟩, True.intro⟩, step304807⟩, True.intro⟩, True.intro⟩, step304808⟩, step304809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135547 : Forces 13 101 11 [1,4,0,8,3,0,10,6,0,0,7,2] [] Required := by
  refine advance 3 5 ?_ step212192
  decide +kernel

theorem step135548 : Forces 13 101 11 [1,4,0,8,3,0,0,6,10,0,7,2] [] Required := by
  refine priced 28 [(1,p 0x19314918a4154c9314418834518828c2),(2,p 0x19314918a41344831439882c518828c2)] ?_
  decide +kernel

theorem step304810 : Forces 13 101 13 [1,4,0,8,3,0,0,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step304811 : Forces 13 101 13 [1,4,12,8,3,0,0,6,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step377874 : Forces 13 101 14 [1,4,0,8,3,12,0,6,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step377875 : Forces 13 101 14 [1,4,13,8,3,12,0,6,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step377876 : Forces 13 101 14 [1,4,0,8,3,12,13,6,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step377877 : Forces 13 101 14 [1,4,0,8,3,12,0,6,13,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step304812 : Forces 13 101 13 [1,4,0,8,3,12,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step377874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377876⟩, True.intro⟩, step377877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377878 : Forces 13 101 14 [1,4,0,8,3,0,12,6,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step377879 : Forces 13 101 14 [1,4,13,8,3,0,12,6,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step418712 : Forces 13 101 15 [1,4,0,8,3,13,12,6,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418713 : Forces 13 101 15 [1,4,14,8,3,13,12,6,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418714 : Forces 13 101 15 [1,4,0,8,3,13,12,6,14,10,7,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step377880 : Forces 13 101 14 [1,4,0,8,3,13,12,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step418712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377881 : Forces 13 101 14 [1,4,0,8,3,0,12,6,13,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step304813 : Forces 13 101 13 [1,4,0,8,3,0,12,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step377878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377879⟩, True.intro⟩, True.intro⟩, step377880⟩, True.intro⟩, True.intro⟩, step377881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377882 : Forces 13 101 14 [1,4,0,8,3,0,0,6,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step377883 : Forces 13 101 14 [1,4,13,8,3,0,0,6,12,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step418715 : Forces 13 101 15 [1,4,0,8,3,13,0,6,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step418716 : Forces 13 101 15 [1,4,14,8,3,13,0,6,12,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step438679 : Forces 13 101 16 [1,4,0,8,3,13,14,6,12,10,7,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step438680 : Forces 13 101 16 [1,4,15,8,3,13,14,6,12,10,7,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step418717 : Forces 13 101 15 [1,4,0,8,3,13,14,6,12,10,7,2] [] Required := by
  refine splitGap ?_ step438679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377884 : Forces 13 101 14 [1,4,0,8,3,13,0,6,12,10,7,2] [] Required := by
  refine splitGap ?_ step418715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377885 : Forces 13 101 14 [1,4,0,8,3,0,13,6,12,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step304814 : Forces 13 101 13 [1,4,0,8,3,0,0,6,12,10,7,2] [] Required := by
  refine splitGap ?_ step377882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377883⟩, True.intro⟩, True.intro⟩, step377884⟩, step377885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212193 : Forces 13 101 12 [1,4,0,8,3,0,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step304810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304811⟩, True.intro⟩, True.intro⟩, step304812⟩, step304813⟩, True.intro⟩, step304814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135549 : Forces 13 101 11 [1,4,0,8,3,0,0,6,0,10,7,2] [] Required := by
  refine advance 3 5 ?_ step212193
  decide +kernel

theorem step75604 : Forces 13 101 10 [1,4,0,8,3,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step135544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135545⟩, True.intro⟩, True.intro⟩, step135546⟩, step135547⟩, True.intro⟩, step135548⟩, step135549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35568 : Forces 13 101 9 [1,4,0,8,3,0,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step75604
  decide +kernel

end Pure13L101
