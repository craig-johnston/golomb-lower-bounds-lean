import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32156 : Forces 13 101 9 [1,3,0,0,5,0,0,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step68465 : Forces 13 101 10 [1,3,8,0,5,0,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step68466 : Forces 13 101 10 [1,3,8,9,5,0,0,7,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step124972 : Forces 13 101 11 [1,3,8,0,5,9,0,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step124973 : Forces 13 101 11 [1,3,8,10,5,9,0,7,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step368353 : Forces 13 101 14 [1,3,8,0,5,9,10,7,0,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step368354 : Forces 13 101 14 [1,3,8,13,5,9,10,7,0,6,0,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step368355 : Forces 13 101 14 [1,3,8,0,5,9,10,7,13,6,0,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step368356 : Forces 13 101 14 [1,3,8,0,5,9,10,7,0,6,13,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step288661 : Forces 13 101 13 [1,3,8,0,5,9,10,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step368353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368355⟩, True.intro⟩, step368356⟩, True.intro⟩
  decide +kernel

theorem step198800 : Forces 13 101 12 [1,3,8,0,5,9,10,7,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step288661
  decide +kernel

theorem step124974 : Forces 13 101 11 [1,3,8,0,5,9,10,7,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step198800
  decide +kernel

theorem step124975 : Forces 13 101 11 [1,3,8,0,5,9,0,7,10,6,0,2] [] Required := by
  refine priced 9998 [(323,p 0x19316a18b48c5a0a94730939478c41862083102),(483,p 0x19316a18b48c5a0a92730839468c41862083102),(1775,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step124976 : Forces 13 101 11 [1,3,8,0,5,9,0,7,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step68467 : Forces 13 101 10 [1,3,8,0,5,9,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step124972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124973⟩, True.intro⟩, True.intro⟩, step124974⟩, True.intro⟩, step124975⟩, True.intro⟩, step124976⟩, True.intro⟩
  decide +kernel

theorem step124977 : Forces 13 101 11 [1,3,8,0,5,0,9,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step124978 : Forces 13 101 11 [1,3,8,10,5,0,9,7,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step368357 : Forces 13 101 14 [1,3,8,0,5,10,9,7,0,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step368358 : Forces 13 101 14 [1,3,8,13,5,10,9,7,0,6,0,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step368359 : Forces 13 101 14 [1,3,8,0,5,10,9,7,13,6,0,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step368360 : Forces 13 101 14 [1,3,8,0,5,10,9,7,0,6,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step288662 : Forces 13 101 13 [1,3,8,0,5,10,9,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step368357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368359⟩, True.intro⟩, step368360⟩, True.intro⟩
  decide +kernel

theorem step198801 : Forces 13 101 12 [1,3,8,0,5,10,9,7,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step288662
  decide +kernel

theorem step124979 : Forces 13 101 11 [1,3,8,0,5,10,9,7,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step198801
  decide +kernel

theorem step124980 : Forces 13 101 11 [1,3,8,0,5,0,9,7,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step124981 : Forces 13 101 11 [1,3,8,0,5,0,9,7,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step68468 : Forces 13 101 10 [1,3,8,0,5,0,9,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step124977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124978⟩, True.intro⟩, step124979⟩, True.intro⟩, True.intro⟩, step124980⟩, True.intro⟩, step124981⟩, True.intro⟩
  decide +kernel

theorem step68469 : Forces 13 101 10 [1,3,8,0,5,0,0,7,9,6,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d4316918b4154c831468a41852082902),(526,p 0xc96b50f3463142108),(526,p 0x318c)] ?_
  decide +kernel

theorem step68470 : Forces 13 101 10 [1,3,8,0,5,0,0,7,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32157 : Forces 13 101 9 [1,3,8,0,5,0,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step68465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68466⟩, True.intro⟩, step68467⟩, step68468⟩, True.intro⟩, step68469⟩, True.intro⟩, step68470⟩, True.intro⟩
  decide +kernel

theorem step68471 : Forces 13 101 10 [1,3,0,8,5,0,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step68472 : Forces 13 101 10 [1,3,9,8,5,0,0,7,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step124982 : Forces 13 101 11 [1,3,0,8,5,9,0,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step124983 : Forces 13 101 11 [1,3,10,8,5,9,0,7,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step124984 : Forces 13 101 11 [1,3,0,8,5,9,10,7,0,6,0,2] [] Required := by
  refine priced 33 [(2,p 0x64c5a8c98940a49c4a4c34618830c2),(1,p 0x64c5a8c98940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step124985 : Forces 13 101 11 [1,3,0,8,5,9,0,7,10,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b48c5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step198802 : Forces 13 101 12 [1,3,0,8,5,9,0,7,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step198803 : Forces 13 101 12 [1,3,11,8,5,9,0,7,0,6,10,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step198804 : Forces 13 101 12 [1,3,0,8,5,9,11,7,0,6,10,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step198805 : Forces 13 101 12 [1,3,0,8,5,9,0,7,11,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step124986 : Forces 13 101 11 [1,3,0,8,5,9,0,7,0,6,10,2] [] Required := by
  refine splitGap ?_ step198802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198804⟩, True.intro⟩, step198805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68473 : Forces 13 101 10 [1,3,0,8,5,9,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step124982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124984⟩, True.intro⟩, step124985⟩, True.intro⟩, step124986⟩, True.intro⟩
  decide +kernel

theorem step124987 : Forces 13 101 11 [1,3,0,8,5,0,9,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124988 : Forces 13 101 11 [1,3,10,8,5,0,9,7,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step124989 : Forces 13 101 11 [1,3,0,8,5,10,9,7,0,6,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c98940a49c4a4c34518828c2),(527,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step124990 : Forces 13 101 11 [1,3,0,8,5,0,9,7,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step124991 : Forces 13 101 11 [1,3,0,8,5,0,9,7,0,6,10,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step68474 : Forces 13 101 10 [1,3,0,8,5,0,9,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step124987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124988⟩, True.intro⟩, True.intro⟩, step124989⟩, True.intro⟩, True.intro⟩, step124990⟩, True.intro⟩, step124991⟩, True.intro⟩
  decide +kernel

theorem step68475 : Forces 13 101 10 [1,3,0,8,5,0,0,7,9,6,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d4316918b4154c831439882c518828c2),(370,p 0x3262d4316918b41544731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step124992 : Forces 13 101 11 [1,3,0,8,5,0,0,7,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step124993 : Forces 13 101 11 [1,3,10,8,5,0,0,7,0,6,9,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step124994 : Forces 13 101 11 [1,3,0,8,5,10,0,7,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step124995 : Forces 13 101 11 [1,3,0,8,5,0,10,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step124996 : Forces 13 101 11 [1,3,0,8,5,0,0,7,10,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step68476 : Forces 13 101 10 [1,3,0,8,5,0,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step124992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124993⟩, True.intro⟩, True.intro⟩, step124994⟩, step124995⟩, True.intro⟩, step124996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32158 : Forces 13 101 9 [1,3,0,8,5,0,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step68471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68472⟩, True.intro⟩, True.intro⟩, step68473⟩, step68474⟩, True.intro⟩, step68475⟩, True.intro⟩, step68476⟩, True.intro⟩
  decide +kernel

theorem step68477 : Forces 13 101 10 [1,3,0,0,5,8,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step68478 : Forces 13 101 10 [1,3,9,0,5,8,0,7,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step124997 : Forces 13 101 11 [1,3,0,9,5,8,0,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step124998 : Forces 13 101 11 [1,3,10,9,5,8,0,7,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step124999 : Forces 13 101 11 [1,3,0,9,5,8,10,7,0,6,0,2] [] Required := by
  refine priced 33 [(2,p 0x64c5a8c98940a49c4a4c34618830c2),(1,p 0x64c5a8c98940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step125000 : Forces 13 101 11 [1,3,0,9,5,8,0,7,10,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b48c5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step198806 : Forces 13 101 12 [1,3,0,9,5,8,0,7,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step198807 : Forces 13 101 12 [1,3,11,9,5,8,0,7,0,6,10,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step198808 : Forces 13 101 12 [1,3,0,9,5,8,11,7,0,6,10,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step198809 : Forces 13 101 12 [1,3,0,9,5,8,0,7,11,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step125001 : Forces 13 101 11 [1,3,0,9,5,8,0,7,0,6,10,2] [] Required := by
  refine splitGap ?_ step198806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198808⟩, True.intro⟩, step198809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68479 : Forces 13 101 10 [1,3,0,9,5,8,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step124997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124999⟩, True.intro⟩, step125000⟩, True.intro⟩, step125001⟩, True.intro⟩
  decide +kernel

theorem step125002 : Forces 13 101 11 [1,3,0,0,5,8,9,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step125003 : Forces 13 101 11 [1,3,10,0,5,8,9,7,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step198810 : Forces 13 101 12 [1,3,0,10,5,8,9,7,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step198811 : Forces 13 101 12 [1,3,11,10,5,8,9,7,0,6,0,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step198812 : Forces 13 101 12 [1,3,0,10,5,8,9,7,11,6,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step198813 : Forces 13 101 12 [1,3,0,10,5,8,9,7,0,6,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step125004 : Forces 13 101 11 [1,3,0,10,5,8,9,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step198810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198812⟩, True.intro⟩, step198813⟩, True.intro⟩
  decide +kernel

theorem step125005 : Forces 13 101 11 [1,3,0,0,5,8,9,7,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step125006 : Forces 13 101 11 [1,3,0,0,5,8,9,7,0,6,10,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step68480 : Forces 13 101 10 [1,3,0,0,5,8,9,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step125002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125003⟩, step125004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125005⟩, True.intro⟩, step125006⟩, True.intro⟩
  decide +kernel

theorem step125007 : Forces 13 101 11 [1,3,0,0,5,8,0,7,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step125008 : Forces 13 101 11 [1,3,10,0,5,8,0,7,9,6,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step125009 : Forces 13 101 11 [1,3,0,10,5,8,0,7,9,6,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step125010 : Forces 13 101 11 [1,3,0,0,5,8,10,7,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step125011 : Forces 13 101 11 [1,3,0,0,5,8,0,7,9,6,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step68481 : Forces 13 101 10 [1,3,0,0,5,8,0,7,9,6,0,2] [] Required := by
  refine splitGap ?_ step125007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125008⟩, step125009⟩, True.intro⟩, True.intro⟩, step125010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125011⟩, True.intro⟩
  decide +kernel

theorem step125012 : Forces 13 101 11 [1,3,0,0,5,8,0,7,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step125013 : Forces 13 101 11 [1,3,10,0,5,8,0,7,0,6,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step125014 : Forces 13 101 11 [1,3,0,10,5,8,0,7,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step125015 : Forces 13 101 11 [1,3,0,0,5,8,10,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step125016 : Forces 13 101 11 [1,3,0,0,5,8,0,7,10,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step68482 : Forces 13 101 10 [1,3,0,0,5,8,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step125012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125013⟩, step125014⟩, True.intro⟩, True.intro⟩, step125015⟩, True.intro⟩, step125016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32159 : Forces 13 101 9 [1,3,0,0,5,8,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step68477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68478⟩, step68479⟩, True.intro⟩, True.intro⟩, step68480⟩, True.intro⟩, step68481⟩, True.intro⟩, step68482⟩, True.intro⟩
  decide +kernel

theorem step68483 : Forces 13 101 10 [1,3,0,0,5,0,8,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step125017 : Forces 13 101 11 [1,3,9,0,5,0,8,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step125018 : Forces 13 101 11 [1,3,9,10,5,0,8,7,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step125019 : Forces 13 101 11 [1,3,9,0,5,10,8,7,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step125020 : Forces 13 101 11 [1,3,9,0,5,0,8,7,10,6,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step125021 : Forces 13 101 11 [1,3,9,0,5,0,8,7,0,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step68484 : Forces 13 101 10 [1,3,9,0,5,0,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step125017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125018⟩, True.intro⟩, step125019⟩, True.intro⟩, True.intro⟩, step125020⟩, True.intro⟩, step125021⟩, True.intro⟩
  decide +kernel

theorem step125022 : Forces 13 101 11 [1,3,0,9,5,0,8,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step125023 : Forces 13 101 11 [1,3,10,9,5,0,8,7,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step125024 : Forces 13 101 11 [1,3,0,9,5,10,8,7,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step125025 : Forces 13 101 11 [1,3,0,9,5,0,8,7,10,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0xc98b50c5a462d04c831439882c518828c2),(834,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step198814 : Forces 13 101 12 [1,3,0,9,5,0,8,7,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step198815 : Forces 13 101 12 [1,3,11,9,5,0,8,7,0,6,10,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step198816 : Forces 13 101 12 [1,3,0,9,5,11,8,7,0,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step198817 : Forces 13 101 12 [1,3,0,9,5,0,8,7,11,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step125026 : Forces 13 101 11 [1,3,0,9,5,0,8,7,0,6,10,2] [] Required := by
  refine splitGap ?_ step198814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198815⟩, True.intro⟩, True.intro⟩, step198816⟩, True.intro⟩, True.intro⟩, step198817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68485 : Forces 13 101 10 [1,3,0,9,5,0,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step125022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125023⟩, True.intro⟩, True.intro⟩, step125024⟩, True.intro⟩, True.intro⟩, step125025⟩, True.intro⟩, step125026⟩, True.intro⟩
  decide +kernel

theorem step125027 : Forces 13 101 11 [1,3,0,0,5,9,8,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step125028 : Forces 13 101 11 [1,3,10,0,5,9,8,7,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step125029 : Forces 13 101 11 [1,3,0,10,5,9,8,7,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step125030 : Forces 13 101 11 [1,3,0,0,5,9,8,7,10,6,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step198818 : Forces 13 101 12 [1,3,0,0,5,9,8,7,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step198819 : Forces 13 101 12 [1,3,11,0,5,9,8,7,0,6,10,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step198820 : Forces 13 101 12 [1,3,0,11,5,9,8,7,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step198821 : Forces 13 101 12 [1,3,0,0,5,9,8,7,11,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step125031 : Forces 13 101 11 [1,3,0,0,5,9,8,7,0,6,10,2] [] Required := by
  refine splitGap ?_ step198818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198819⟩, step198820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68486 : Forces 13 101 10 [1,3,0,0,5,9,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step125027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125028⟩, step125029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125030⟩, True.intro⟩, step125031⟩, True.intro⟩
  decide +kernel

theorem step68487 : Forces 13 101 10 [1,3,0,0,5,0,8,7,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step68488 : Forces 13 101 10 [1,3,0,0,5,0,8,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step32160 : Forces 13 101 9 [1,3,0,0,5,0,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step68483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68484⟩, step68485⟩, True.intro⟩, step68486⟩, True.intro⟩, True.intro⟩, step68487⟩, True.intro⟩, step68488⟩, True.intro⟩
  decide +kernel

theorem step32161 : Forces 13 101 9 [1,3,0,0,5,0,0,7,8,6,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step68489 : Forces 13 101 10 [1,3,0,0,5,0,0,7,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step68490 : Forces 13 101 10 [1,3,9,0,5,0,0,7,0,6,8,2] [] Required := by
  refine priced 9998 [(526,p 0xc98941344831468a41852082902),(1053,p 0xa9294113463142908),(1053,p 0x1294913463142908),(1052,p 0x1294913463142108)] ?_
  decide +kernel

theorem step68491 : Forces 13 101 10 [1,3,0,9,5,0,0,7,0,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step68492 : Forces 13 101 10 [1,3,0,0,5,9,0,7,0,6,8,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step68493 : Forces 13 101 10 [1,3,0,0,5,0,9,7,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step68494 : Forces 13 101 10 [1,3,0,0,5,0,0,7,9,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step32162 : Forces 13 101 9 [1,3,0,0,5,0,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step68489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68490⟩, step68491⟩, True.intro⟩, step68492⟩, step68493⟩, True.intro⟩, step68494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14432 : Forces 13 101 8 [1,3,0,0,5,0,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step32156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32157⟩, step32158⟩, True.intro⟩, step32159⟩, step32160⟩, True.intro⟩, step32161⟩, True.intro⟩, step32162⟩, True.intro⟩
  decide +kernel

theorem step32163 : Forces 13 101 9 [1,3,0,0,5,0,0,0,7,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step68495 : Forces 13 101 10 [1,3,8,0,5,0,0,0,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831478a41852082902),(1,p 0x64c5a862d24d344731468841842082102),(1,p 0x3262d44d13c63142908)] ?_
  decide +kernel

theorem step68496 : Forces 13 101 10 [1,3,8,9,5,0,0,0,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c83143988),(1,p 0x64c5a862d24d34473143188),(1,p 0x19316a2689e318a)] ?_
  decide +kernel

theorem step68497 : Forces 13 101 10 [1,3,8,0,5,9,0,0,7,6,0,2] [] Required := by
  refine priced 9998 [(357,p 0x3262d4316932a94730939478c41862083102),(595,p 0x3262d431692a990730739468a41852082902),(1786,p 0x316b2239ce)] ?_
  decide +kernel

theorem step125032 : Forces 13 101 11 [1,3,8,0,5,0,9,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step125033 : Forces 13 101 11 [1,3,8,10,5,0,9,0,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step413828 : Forces 13 101 15 [1,3,8,0,5,10,9,0,7,6,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step413829 : Forces 13 101 15 [1,3,8,14,5,10,9,0,7,6,0,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step413830 : Forces 13 101 15 [1,3,8,0,5,10,9,14,7,6,0,2] [] Required := by
  refine priced 9998 [(769,p 0x19316a18b48c5a078c41862083102),(3846,p 0x5ad6)] ?_
  decide +kernel

theorem step413831 : Forces 13 101 15 [1,3,8,0,5,10,9,0,7,6,14,2] [] Required := by
  refine priced 9 [(1,p 0xa92838841868a41852082902),(3,p 0x4210)] ?_
  decide +kernel

theorem step368361 : Forces 13 101 14 [1,3,8,0,5,10,9,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step413828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413830⟩, True.intro⟩, True.intro⟩, step413831⟩, True.intro⟩
  decide +kernel

theorem step288663 : Forces 13 101 13 [1,3,8,0,5,10,9,0,7,6,0,2] [] Required := by
  refine advance 8 10 ?_ step368361
  decide +kernel

theorem step198822 : Forces 13 101 12 [1,3,8,0,5,10,9,0,7,6,0,2] [] Required := by
  refine advance 0 3 ?_ step288663
  decide +kernel

theorem step125034 : Forces 13 101 11 [1,3,8,0,5,10,9,0,7,6,0,2] [] Required := by
  refine advance 1 3 ?_ step198822
  decide +kernel

theorem step125035 : Forces 13 101 11 [1,3,8,0,5,0,9,10,7,6,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step125036 : Forces 13 101 11 [1,3,8,0,5,0,9,0,7,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step68498 : Forces 13 101 10 [1,3,8,0,5,0,9,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step125032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125033⟩, True.intro⟩, step125034⟩, True.intro⟩, step125035⟩, True.intro⟩, True.intro⟩, step125036⟩, True.intro⟩
  decide +kernel

theorem step68499 : Forces 13 101 10 [1,3,8,0,5,0,0,9,7,6,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d4316918b4154c831468a41852082902),(526,p 0xc96b50f3463142108),(526,p 0x318c)] ?_
  decide +kernel

theorem step68500 : Forces 13 101 10 [1,3,8,0,5,0,0,0,7,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32164 : Forces 13 101 9 [1,3,8,0,5,0,0,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step68495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68496⟩, True.intro⟩, step68497⟩, step68498⟩, step68499⟩, True.intro⟩, True.intro⟩, step68500⟩, True.intro⟩
  decide +kernel

theorem step32165 : Forces 13 101 9 [1,3,0,8,5,0,0,0,7,6,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step32166 : Forces 13 101 9 [1,3,0,0,5,8,0,0,7,6,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step68501 : Forces 13 101 10 [1,3,0,0,5,0,8,0,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step68502 : Forces 13 101 10 [1,3,9,0,5,0,8,0,7,6,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step125037 : Forces 13 101 11 [1,3,0,9,5,0,8,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step125038 : Forces 13 101 11 [1,3,10,9,5,0,8,0,7,6,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step198823 : Forces 13 101 12 [1,3,0,9,5,10,8,0,7,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step198824 : Forces 13 101 12 [1,3,11,9,5,10,8,0,7,6,0,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step198825 : Forces 13 101 12 [1,3,0,9,5,10,8,11,7,6,0,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step198826 : Forces 13 101 12 [1,3,0,9,5,10,8,0,7,6,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step125039 : Forces 13 101 11 [1,3,0,9,5,10,8,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step198823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198825⟩, True.intro⟩, True.intro⟩, step198826⟩, True.intro⟩
  decide +kernel

theorem step125040 : Forces 13 101 11 [1,3,0,9,5,0,8,10,7,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0xc98b50c5a462d04c831439882c518828c2),(834,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step198827 : Forces 13 101 12 [1,3,0,9,5,0,8,0,7,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198828 : Forces 13 101 12 [1,3,11,9,5,0,8,0,7,6,10,2] [] Required := by
  refine collision 2 5 8 12 25 ?_
  decide +kernel

theorem step198829 : Forces 13 101 12 [1,3,0,9,5,11,8,0,7,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step198830 : Forces 13 101 12 [1,3,0,9,5,0,8,11,7,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step125041 : Forces 13 101 11 [1,3,0,9,5,0,8,0,7,6,10,2] [] Required := by
  refine splitGap ?_ step198827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198828⟩, True.intro⟩, True.intro⟩, step198829⟩, True.intro⟩, step198830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68503 : Forces 13 101 10 [1,3,0,9,5,0,8,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step125037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125038⟩, True.intro⟩, True.intro⟩, step125039⟩, True.intro⟩, step125040⟩, True.intro⟩, True.intro⟩, step125041⟩, True.intro⟩
  decide +kernel

theorem step125042 : Forces 13 101 11 [1,3,0,0,5,9,8,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step125043 : Forces 13 101 11 [1,3,10,0,5,9,8,0,7,6,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step198831 : Forces 13 101 12 [1,3,0,10,5,9,8,0,7,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step198832 : Forces 13 101 12 [1,3,11,10,5,9,8,0,7,6,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step198833 : Forces 13 101 12 [1,3,0,10,5,9,8,11,7,6,0,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step198834 : Forces 13 101 12 [1,3,0,10,5,9,8,0,7,6,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step125044 : Forces 13 101 11 [1,3,0,10,5,9,8,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step198831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198833⟩, True.intro⟩, True.intro⟩, step198834⟩, True.intro⟩
  decide +kernel

theorem step125045 : Forces 13 101 11 [1,3,0,0,5,9,8,10,7,6,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step125046 : Forces 13 101 11 [1,3,0,0,5,9,8,0,7,6,10,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step68504 : Forces 13 101 10 [1,3,0,0,5,9,8,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step125042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125043⟩, step125044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125045⟩, True.intro⟩, True.intro⟩, step125046⟩, True.intro⟩
  decide +kernel

theorem step68505 : Forces 13 101 10 [1,3,0,0,5,0,8,9,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step125047 : Forces 13 101 11 [1,3,0,0,5,0,8,0,7,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step125048 : Forces 13 101 11 [1,3,10,0,5,0,8,0,7,6,9,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step125049 : Forces 13 101 11 [1,3,0,10,5,0,8,0,7,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step125050 : Forces 13 101 11 [1,3,0,0,5,10,8,0,7,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step125051 : Forces 13 101 11 [1,3,0,0,5,0,8,10,7,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step68506 : Forces 13 101 10 [1,3,0,0,5,0,8,0,7,6,9,2] [] Required := by
  refine splitGap ?_ step125047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125048⟩, step125049⟩, True.intro⟩, step125050⟩, True.intro⟩, step125051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32167 : Forces 13 101 9 [1,3,0,0,5,0,8,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step68501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68502⟩, step68503⟩, True.intro⟩, step68504⟩, True.intro⟩, step68505⟩, True.intro⟩, True.intro⟩, step68506⟩, True.intro⟩
  decide +kernel

theorem step32168 : Forces 13 101 9 [1,3,0,0,5,0,0,8,7,6,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step68507 : Forces 13 101 10 [1,3,0,0,5,0,0,0,7,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step68508 : Forces 13 101 10 [1,3,9,0,5,0,0,0,7,6,8,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step68509 : Forces 13 101 10 [1,3,0,9,5,0,0,0,7,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step68510 : Forces 13 101 10 [1,3,0,0,5,9,0,0,7,6,8,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step68511 : Forces 13 101 10 [1,3,0,0,5,0,9,0,7,6,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x4c841c78c628b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step68512 : Forces 13 101 10 [1,3,0,0,5,0,0,9,7,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step32169 : Forces 13 101 9 [1,3,0,0,5,0,0,0,7,6,8,2] [] Required := by
  refine splitGap ?_ step68507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68508⟩, step68509⟩, True.intro⟩, step68510⟩, step68511⟩, step68512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14433 : Forces 13 101 8 [1,3,0,0,5,0,0,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step32163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32164⟩, step32165⟩, True.intro⟩, step32166⟩, step32167⟩, step32168⟩, True.intro⟩, True.intro⟩, step32169⟩, True.intro⟩
  decide +kernel

theorem step32170 : Forces 13 101 9 [1,3,0,0,5,0,0,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step32171 : Forces 13 101 9 [1,3,8,0,5,0,0,0,0,6,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x154513463142908),(3334,p 0x4d13c63182108)] ?_
  decide +kernel

theorem step32172 : Forces 13 101 9 [1,3,0,8,5,0,0,0,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step32173 : Forces 13 101 9 [1,3,0,0,5,8,0,0,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step125052 : Forces 13 101 11 [1,3,0,0,5,0,8,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step125053 : Forces 13 101 11 [1,3,10,0,5,0,8,0,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step125054 : Forces 13 101 11 [1,3,0,10,5,0,8,0,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step125055 : Forces 13 101 11 [1,3,0,0,5,10,8,0,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step198835 : Forces 13 101 12 [1,3,0,0,5,0,8,10,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step198836 : Forces 13 101 12 [1,3,11,0,5,0,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step288664 : Forces 13 101 13 [1,3,0,11,5,0,8,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step288665 : Forces 13 101 13 [1,3,12,11,5,0,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413832 : Forces 13 101 15 [1,3,0,11,5,12,8,10,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413833 : Forces 13 101 15 [1,3,14,11,5,12,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step413834 : Forces 13 101 15 [1,3,0,11,5,12,8,10,14,6,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step368362 : Forces 13 101 14 [1,3,0,11,5,12,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step413832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288666 : Forces 13 101 13 [1,3,0,11,5,12,8,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step368362
  decide +kernel

theorem step288667 : Forces 13 101 13 [1,3,0,11,5,0,8,10,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step198837 : Forces 13 101 12 [1,3,0,11,5,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step288664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288665⟩, True.intro⟩, True.intro⟩, step288666⟩, True.intro⟩, True.intro⟩, step288667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288668 : Forces 13 101 13 [1,3,0,0,5,11,8,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step288669 : Forces 13 101 13 [1,3,12,0,5,11,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413835 : Forces 13 101 15 [1,3,0,12,5,11,8,10,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413836 : Forces 13 101 15 [1,3,14,12,5,11,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step413837 : Forces 13 101 15 [1,3,0,12,5,11,8,10,14,6,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step368363 : Forces 13 101 14 [1,3,0,12,5,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step413835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288670 : Forces 13 101 13 [1,3,0,12,5,11,8,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step368363
  decide +kernel

theorem step288671 : Forces 13 101 13 [1,3,0,0,5,11,8,10,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step198838 : Forces 13 101 12 [1,3,0,0,5,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step288668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288669⟩, step288670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288672 : Forces 13 101 13 [1,3,0,0,5,0,8,10,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step288673 : Forces 13 101 13 [1,3,12,0,5,0,8,10,11,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step288674 : Forces 13 101 13 [1,3,0,12,5,0,8,10,11,6,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step288675 : Forces 13 101 13 [1,3,0,0,5,12,8,10,11,6,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step198839 : Forces 13 101 12 [1,3,0,0,5,0,8,10,11,6,7,2] [] Required := by
  refine splitGap ?_ step288672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288673⟩, step288674⟩, True.intro⟩, step288675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125056 : Forces 13 101 11 [1,3,0,0,5,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step198835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198836⟩, step198837⟩, True.intro⟩, step198838⟩, True.intro⟩, True.intro⟩, step198839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198840 : Forces 13 101 12 [1,3,0,0,5,0,8,0,10,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step198841 : Forces 13 101 12 [1,3,11,0,5,0,8,0,10,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step198842 : Forces 13 101 12 [1,3,0,11,5,0,8,0,10,6,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step198843 : Forces 13 101 12 [1,3,0,0,5,11,8,0,10,6,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step288676 : Forces 13 101 13 [1,3,0,0,5,0,8,11,10,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step288677 : Forces 13 101 13 [1,3,12,0,5,0,8,11,10,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413838 : Forces 13 101 15 [1,3,0,12,5,0,8,11,10,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413839 : Forces 13 101 15 [1,3,14,12,5,0,8,11,10,6,7,2] [] Required := by
  refine collision 1 5 7 11 34 ?_
  decide +kernel

theorem step413840 : Forces 13 101 15 [1,3,0,12,5,14,8,11,10,6,7,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step368364 : Forces 13 101 14 [1,3,0,12,5,0,8,11,10,6,7,2] [] Required := by
  refine splitGap ?_ step413838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413839⟩, True.intro⟩, True.intro⟩, step413840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288678 : Forces 13 101 13 [1,3,0,12,5,0,8,11,10,6,7,2] [] Required := by
  refine advance 9 11 ?_ step368364
  decide +kernel

theorem step288679 : Forces 13 101 13 [1,3,0,0,5,12,8,11,10,6,7,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step198844 : Forces 13 101 12 [1,3,0,0,5,0,8,11,10,6,7,2] [] Required := by
  refine splitGap ?_ step288676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288677⟩, step288678⟩, True.intro⟩, step288679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125057 : Forces 13 101 11 [1,3,0,0,5,0,8,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step198840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198841⟩, step198842⟩, True.intro⟩, step198843⟩, True.intro⟩, step198844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68513 : Forces 13 101 10 [1,3,0,0,5,0,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step125052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125053⟩, step125054⟩, True.intro⟩, step125055⟩, True.intro⟩, step125056⟩, step125057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32174 : Forces 13 101 9 [1,3,0,0,5,0,8,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step68513
  decide +kernel

theorem step125058 : Forces 13 101 11 [1,3,0,0,5,0,0,8,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step125059 : Forces 13 101 11 [1,3,10,0,5,0,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step125060 : Forces 13 101 11 [1,3,0,10,5,0,0,8,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step125061 : Forces 13 101 11 [1,3,0,0,5,10,0,8,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step198845 : Forces 13 101 12 [1,3,0,0,5,0,10,8,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step198846 : Forces 13 101 12 [1,3,11,0,5,0,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step288680 : Forces 13 101 13 [1,3,0,11,5,0,10,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step288681 : Forces 13 101 13 [1,3,12,11,5,0,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413841 : Forces 13 101 15 [1,3,0,11,5,12,10,8,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413842 : Forces 13 101 15 [1,3,14,11,5,12,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step413843 : Forces 13 101 15 [1,3,0,11,5,12,10,8,14,6,7,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step368365 : Forces 13 101 14 [1,3,0,11,5,12,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step413841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288682 : Forces 13 101 13 [1,3,0,11,5,12,10,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step368365
  decide +kernel

theorem step288683 : Forces 13 101 13 [1,3,0,11,5,0,10,8,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step198847 : Forces 13 101 12 [1,3,0,11,5,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step288680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288681⟩, True.intro⟩, True.intro⟩, step288682⟩, True.intro⟩, True.intro⟩, step288683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288684 : Forces 13 101 13 [1,3,0,0,5,11,10,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step288685 : Forces 13 101 13 [1,3,12,0,5,11,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413844 : Forces 13 101 15 [1,3,0,12,5,11,10,8,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413845 : Forces 13 101 15 [1,3,14,12,5,11,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step413846 : Forces 13 101 15 [1,3,0,12,5,11,10,8,14,6,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step368366 : Forces 13 101 14 [1,3,0,12,5,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step413844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288686 : Forces 13 101 13 [1,3,0,12,5,11,10,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step368366
  decide +kernel

theorem step288687 : Forces 13 101 13 [1,3,0,0,5,11,10,8,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step198848 : Forces 13 101 12 [1,3,0,0,5,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step288684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288685⟩, step288686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288688 : Forces 13 101 13 [1,3,0,0,5,0,10,8,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step288689 : Forces 13 101 13 [1,3,12,0,5,0,10,8,11,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step288690 : Forces 13 101 13 [1,3,0,12,5,0,10,8,11,6,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step288691 : Forces 13 101 13 [1,3,0,0,5,12,10,8,11,6,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step198849 : Forces 13 101 12 [1,3,0,0,5,0,10,8,11,6,7,2] [] Required := by
  refine splitGap ?_ step288688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288689⟩, step288690⟩, True.intro⟩, step288691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125062 : Forces 13 101 11 [1,3,0,0,5,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step198845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198846⟩, step198847⟩, True.intro⟩, step198848⟩, True.intro⟩, True.intro⟩, step198849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125063 : Forces 13 101 11 [1,3,0,0,5,0,0,8,10,6,7,2] [] Required := by
  refine priced 3 [(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step68514 : Forces 13 101 10 [1,3,0,0,5,0,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step125058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125059⟩, step125060⟩, True.intro⟩, step125061⟩, step125062⟩, True.intro⟩, step125063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32175 : Forces 13 101 9 [1,3,0,0,5,0,0,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step68514
  decide +kernel

theorem step32176 : Forces 13 101 9 [1,3,0,0,5,0,0,0,8,6,7,2] [] Required := by
  refine priced 4 [(1,p 0x9a278c628b1c318818c2),(1,p 0x44f18c61618c6)] ?_
  decide +kernel

theorem step14434 : Forces 13 101 8 [1,3,0,0,5,0,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step32170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32171⟩, step32172⟩, True.intro⟩, step32173⟩, step32174⟩, step32175⟩, step32176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14435 : Forces 13 101 8 [1,3,0,0,5,0,0,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step14436 : Forces 13 101 8 [1,3,7,0,5,0,0,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x154d13c63182108)] ?_
  decide +kernel

theorem step68515 : Forces 13 101 10 [1,3,0,7,5,0,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step68516 : Forces 13 101 10 [1,3,9,7,5,0,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

end Pure13L101
