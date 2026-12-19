import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33028 : Forces 13 101 9 [1,3,0,0,7,0,0,5,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step70851 : Forces 13 101 10 [1,3,8,0,7,0,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step70852 : Forces 13 101 10 [1,3,8,9,7,0,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step128598 : Forces 13 101 11 [1,3,8,0,7,9,0,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step128599 : Forces 13 101 11 [1,3,8,10,7,9,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step372196 : Forces 13 101 14 [1,3,8,0,7,9,10,5,0,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step372197 : Forces 13 101 14 [1,3,8,13,7,9,10,5,0,6,0,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step372198 : Forces 13 101 14 [1,3,8,0,7,9,10,5,13,6,0,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step372199 : Forces 13 101 14 [1,3,8,0,7,9,10,5,0,6,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step293819 : Forces 13 101 13 [1,3,8,0,7,9,10,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step372196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372198⟩, True.intro⟩, step372199⟩, True.intro⟩
  decide +kernel

theorem step203044 : Forces 13 101 12 [1,3,8,0,7,9,10,5,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step293819
  decide +kernel

theorem step128600 : Forces 13 101 11 [1,3,8,0,7,9,10,5,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step203044
  decide +kernel

theorem step128601 : Forces 13 101 11 [1,3,8,0,7,9,0,5,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step128602 : Forces 13 101 11 [1,3,8,0,7,9,0,5,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step70853 : Forces 13 101 10 [1,3,8,0,7,9,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128599⟩, True.intro⟩, True.intro⟩, step128600⟩, True.intro⟩, step128601⟩, True.intro⟩, step128602⟩, True.intro⟩
  decide +kernel

theorem step128603 : Forces 13 101 11 [1,3,8,0,7,0,9,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step128604 : Forces 13 101 11 [1,3,8,10,7,0,9,5,0,6,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step372200 : Forces 13 101 14 [1,3,8,0,7,10,9,5,0,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step372201 : Forces 13 101 14 [1,3,8,13,7,10,9,5,0,6,0,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step372202 : Forces 13 101 14 [1,3,8,0,7,10,9,5,13,6,0,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step372203 : Forces 13 101 14 [1,3,8,0,7,10,9,5,0,6,13,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step293820 : Forces 13 101 13 [1,3,8,0,7,10,9,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step372200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372202⟩, True.intro⟩, step372203⟩, True.intro⟩
  decide +kernel

theorem step203045 : Forces 13 101 12 [1,3,8,0,7,10,9,5,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step293820
  decide +kernel

theorem step128605 : Forces 13 101 11 [1,3,8,0,7,10,9,5,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step203045
  decide +kernel

theorem step128606 : Forces 13 101 11 [1,3,8,0,7,0,9,5,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step128607 : Forces 13 101 11 [1,3,8,0,7,0,9,5,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step70854 : Forces 13 101 10 [1,3,8,0,7,0,9,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128604⟩, True.intro⟩, step128605⟩, True.intro⟩, True.intro⟩, step128606⟩, True.intro⟩, step128607⟩, True.intro⟩
  decide +kernel

theorem step70855 : Forces 13 101 10 [1,3,8,0,7,0,0,5,9,6,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d4316918b4154c831468a41852082902),(526,p 0xc96b50f3463142108),(526,p 0x318c)] ?_
  decide +kernel

theorem step70856 : Forces 13 101 10 [1,3,8,0,7,0,0,5,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step33029 : Forces 13 101 9 [1,3,8,0,7,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step70851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70852⟩, True.intro⟩, step70853⟩, step70854⟩, True.intro⟩, step70855⟩, True.intro⟩, step70856⟩, True.intro⟩
  decide +kernel

theorem step70857 : Forces 13 101 10 [1,3,0,8,7,0,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step70858 : Forces 13 101 10 [1,3,9,8,7,0,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step128608 : Forces 13 101 11 [1,3,0,8,7,9,0,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step128609 : Forces 13 101 11 [1,3,10,8,7,9,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step128610 : Forces 13 101 11 [1,3,0,8,7,9,10,5,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step128611 : Forces 13 101 11 [1,3,0,8,7,9,0,5,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step128612 : Forces 13 101 11 [1,3,0,8,7,9,0,5,0,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step70859 : Forces 13 101 10 [1,3,0,8,7,9,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128610⟩, True.intro⟩, step128611⟩, True.intro⟩, step128612⟩, True.intro⟩
  decide +kernel

theorem step128613 : Forces 13 101 11 [1,3,0,8,7,0,9,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128614 : Forces 13 101 11 [1,3,10,8,7,0,9,5,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step203046 : Forces 13 101 12 [1,3,0,8,7,10,9,5,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step203047 : Forces 13 101 12 [1,3,11,8,7,10,9,5,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step203048 : Forces 13 101 12 [1,3,0,8,7,10,9,5,11,6,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step203049 : Forces 13 101 12 [1,3,0,8,7,10,9,5,0,6,11,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step128615 : Forces 13 101 11 [1,3,0,8,7,10,9,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step203046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203048⟩, True.intro⟩, step203049⟩, True.intro⟩
  decide +kernel

theorem step128616 : Forces 13 101 11 [1,3,0,8,7,0,9,5,10,6,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step203050 : Forces 13 101 12 [1,3,0,8,7,0,9,5,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step203051 : Forces 13 101 12 [1,3,11,8,7,0,9,5,0,6,10,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step203052 : Forces 13 101 12 [1,3,0,8,7,11,9,5,0,6,10,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step203053 : Forces 13 101 12 [1,3,0,8,7,0,9,5,11,6,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step128617 : Forces 13 101 11 [1,3,0,8,7,0,9,5,0,6,10,2] [] Required := by
  refine splitGap ?_ step203050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203051⟩, True.intro⟩, True.intro⟩, step203052⟩, True.intro⟩, True.intro⟩, step203053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70860 : Forces 13 101 10 [1,3,0,8,7,0,9,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128614⟩, True.intro⟩, True.intro⟩, step128615⟩, True.intro⟩, True.intro⟩, step128616⟩, True.intro⟩, step128617⟩, True.intro⟩
  decide +kernel

theorem step70861 : Forces 13 101 10 [1,3,0,8,7,0,0,5,9,6,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step70862 : Forces 13 101 10 [1,3,0,8,7,0,0,5,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step33030 : Forces 13 101 9 [1,3,0,8,7,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step70857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70858⟩, True.intro⟩, True.intro⟩, step70859⟩, step70860⟩, True.intro⟩, step70861⟩, True.intro⟩, step70862⟩, True.intro⟩
  decide +kernel

theorem step70863 : Forces 13 101 10 [1,3,0,0,7,8,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step128618 : Forces 13 101 11 [1,3,9,0,7,8,0,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step128619 : Forces 13 101 11 [1,3,9,10,7,8,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step128620 : Forces 13 101 11 [1,3,9,0,7,8,10,5,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step128621 : Forces 13 101 11 [1,3,9,0,7,8,0,5,10,6,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step128622 : Forces 13 101 11 [1,3,9,0,7,8,0,5,0,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step70864 : Forces 13 101 10 [1,3,9,0,7,8,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128619⟩, True.intro⟩, True.intro⟩, step128620⟩, True.intro⟩, step128621⟩, True.intro⟩, step128622⟩, True.intro⟩
  decide +kernel

theorem step128623 : Forces 13 101 11 [1,3,0,9,7,8,0,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step128624 : Forces 13 101 11 [1,3,10,9,7,8,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step128625 : Forces 13 101 11 [1,3,0,9,7,8,10,5,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step128626 : Forces 13 101 11 [1,3,0,9,7,8,0,5,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step128627 : Forces 13 101 11 [1,3,0,9,7,8,0,5,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step70865 : Forces 13 101 10 [1,3,0,9,7,8,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128625⟩, True.intro⟩, step128626⟩, True.intro⟩, step128627⟩, True.intro⟩
  decide +kernel

theorem step128628 : Forces 13 101 11 [1,3,0,0,7,8,9,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step128629 : Forces 13 101 11 [1,3,10,0,7,8,9,5,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step128630 : Forces 13 101 11 [1,3,0,10,7,8,9,5,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step128631 : Forces 13 101 11 [1,3,0,0,7,8,9,5,10,6,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step203054 : Forces 13 101 12 [1,3,0,0,7,8,9,5,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step203055 : Forces 13 101 12 [1,3,11,0,7,8,9,5,0,6,10,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step203056 : Forces 13 101 12 [1,3,0,11,7,8,9,5,0,6,10,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step203057 : Forces 13 101 12 [1,3,0,0,7,8,9,5,11,6,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step128632 : Forces 13 101 11 [1,3,0,0,7,8,9,5,0,6,10,2] [] Required := by
  refine splitGap ?_ step203054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203055⟩, step203056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70866 : Forces 13 101 10 [1,3,0,0,7,8,9,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128629⟩, step128630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128631⟩, True.intro⟩, step128632⟩, True.intro⟩
  decide +kernel

theorem step70867 : Forces 13 101 10 [1,3,0,0,7,8,0,5,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step70868 : Forces 13 101 10 [1,3,0,0,7,8,0,5,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step33031 : Forces 13 101 9 [1,3,0,0,7,8,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step70863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70864⟩, step70865⟩, True.intro⟩, True.intro⟩, step70866⟩, True.intro⟩, step70867⟩, True.intro⟩, step70868⟩, True.intro⟩
  decide +kernel

theorem step70869 : Forces 13 101 10 [1,3,0,0,7,0,8,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step70870 : Forces 13 101 10 [1,3,9,0,7,0,8,5,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step128633 : Forces 13 101 11 [1,3,0,9,7,0,8,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128634 : Forces 13 101 11 [1,3,10,9,7,0,8,5,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step203058 : Forces 13 101 12 [1,3,0,9,7,10,8,5,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step203059 : Forces 13 101 12 [1,3,11,9,7,10,8,5,0,6,0,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step203060 : Forces 13 101 12 [1,3,0,9,7,10,8,5,11,6,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step203061 : Forces 13 101 12 [1,3,0,9,7,10,8,5,0,6,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step128635 : Forces 13 101 11 [1,3,0,9,7,10,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step203058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203060⟩, True.intro⟩, step203061⟩, True.intro⟩
  decide +kernel

theorem step128636 : Forces 13 101 11 [1,3,0,9,7,0,8,5,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step128637 : Forces 13 101 11 [1,3,0,9,7,0,8,5,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step70871 : Forces 13 101 10 [1,3,0,9,7,0,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128634⟩, True.intro⟩, True.intro⟩, step128635⟩, True.intro⟩, True.intro⟩, step128636⟩, True.intro⟩, step128637⟩, True.intro⟩
  decide +kernel

theorem step128638 : Forces 13 101 11 [1,3,0,0,7,9,8,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step128639 : Forces 13 101 11 [1,3,10,0,7,9,8,5,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step128640 : Forces 13 101 11 [1,3,0,10,7,9,8,5,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step128641 : Forces 13 101 11 [1,3,0,0,7,9,8,5,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step128642 : Forces 13 101 11 [1,3,0,0,7,9,8,5,0,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step70872 : Forces 13 101 10 [1,3,0,0,7,9,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128639⟩, step128640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128641⟩, True.intro⟩, step128642⟩, True.intro⟩
  decide +kernel

theorem step70873 : Forces 13 101 10 [1,3,0,0,7,0,8,5,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step128643 : Forces 13 101 11 [1,3,0,0,7,0,8,5,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step128644 : Forces 13 101 11 [1,3,10,0,7,0,8,5,0,6,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step128645 : Forces 13 101 11 [1,3,0,10,7,0,8,5,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step128646 : Forces 13 101 11 [1,3,0,0,7,10,8,5,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step128647 : Forces 13 101 11 [1,3,0,0,7,0,8,5,10,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step70874 : Forces 13 101 10 [1,3,0,0,7,0,8,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step128643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128644⟩, step128645⟩, True.intro⟩, step128646⟩, True.intro⟩, True.intro⟩, step128647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33032 : Forces 13 101 9 [1,3,0,0,7,0,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step70869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70870⟩, step70871⟩, True.intro⟩, step70872⟩, True.intro⟩, True.intro⟩, step70873⟩, True.intro⟩, step70874⟩, True.intro⟩
  decide +kernel

theorem step33033 : Forces 13 101 9 [1,3,0,0,7,0,0,5,8,6,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step70875 : Forces 13 101 10 [1,3,0,0,7,0,0,5,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step70876 : Forces 13 101 10 [1,3,9,0,7,0,0,5,0,6,8,2] [] Required := by
  refine priced 9998 [(526,p 0xc98941344831468a41852082902),(1053,p 0xa9294113463142908),(1053,p 0x1294913463142908),(1052,p 0x1294913463142108)] ?_
  decide +kernel

theorem step70877 : Forces 13 101 10 [1,3,0,9,7,0,0,5,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step70878 : Forces 13 101 10 [1,3,0,0,7,9,0,5,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step70879 : Forces 13 101 10 [1,3,0,0,7,0,9,5,0,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step70880 : Forces 13 101 10 [1,3,0,0,7,0,0,5,9,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step33034 : Forces 13 101 9 [1,3,0,0,7,0,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step70875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70876⟩, step70877⟩, True.intro⟩, step70878⟩, step70879⟩, True.intro⟩, step70880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14622 : Forces 13 101 8 [1,3,0,0,7,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step33028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33029⟩, step33030⟩, True.intro⟩, step33031⟩, step33032⟩, True.intro⟩, step33033⟩, True.intro⟩, step33034⟩, True.intro⟩
  decide +kernel

theorem step33035 : Forces 13 101 9 [1,3,0,0,0,7,0,5,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step70881 : Forces 13 101 10 [1,3,8,0,0,7,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step70882 : Forces 13 101 10 [1,3,8,9,0,7,0,5,0,6,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step128648 : Forces 13 101 11 [1,3,8,0,9,7,0,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step128649 : Forces 13 101 11 [1,3,8,10,9,7,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step372204 : Forces 13 101 14 [1,3,8,0,9,7,10,5,0,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step372205 : Forces 13 101 14 [1,3,8,13,9,7,10,5,0,6,0,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step372206 : Forces 13 101 14 [1,3,8,0,9,7,10,5,13,6,0,2] [] Required := by
  refine priced 9998 [(833,p 0xc98b50c5a468a41852082902),(2500,p 0xc5ac2108)] ?_
  decide +kernel

theorem step372207 : Forces 13 101 14 [1,3,8,0,9,7,10,5,0,6,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step293821 : Forces 13 101 13 [1,3,8,0,9,7,10,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step372204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372206⟩, True.intro⟩, step372207⟩, True.intro⟩
  decide +kernel

theorem step203062 : Forces 13 101 12 [1,3,8,0,9,7,10,5,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step293821
  decide +kernel

theorem step128650 : Forces 13 101 11 [1,3,8,0,9,7,10,5,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step203062
  decide +kernel

theorem step128651 : Forces 13 101 11 [1,3,8,0,9,7,0,5,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step128652 : Forces 13 101 11 [1,3,8,0,9,7,0,5,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step70883 : Forces 13 101 10 [1,3,8,0,9,7,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128649⟩, True.intro⟩, True.intro⟩, step128650⟩, True.intro⟩, step128651⟩, True.intro⟩, step128652⟩, True.intro⟩
  decide +kernel

theorem step70884 : Forces 13 101 10 [1,3,8,0,0,7,9,5,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a2a525025272258841842082102),(2,p 0xc98b51529281e58841842082102),(1,p 0xc98b51525281e2108)] ?_
  decide +kernel

theorem step70885 : Forces 13 101 10 [1,3,8,0,0,7,0,5,9,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step70886 : Forces 13 101 10 [1,3,8,0,0,7,0,5,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step33036 : Forces 13 101 9 [1,3,8,0,0,7,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step70881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70882⟩, step70883⟩, True.intro⟩, step70884⟩, True.intro⟩, step70885⟩, True.intro⟩, step70886⟩, True.intro⟩
  decide +kernel

theorem step70887 : Forces 13 101 10 [1,3,0,8,0,7,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step70888 : Forces 13 101 10 [1,3,9,8,0,7,0,5,0,6,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step128653 : Forces 13 101 11 [1,3,0,8,9,7,0,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step128654 : Forces 13 101 11 [1,3,10,8,9,7,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step128655 : Forces 13 101 11 [1,3,0,8,9,7,10,5,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step128656 : Forces 13 101 11 [1,3,0,8,9,7,0,5,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step128657 : Forces 13 101 11 [1,3,0,8,9,7,0,5,0,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step70889 : Forces 13 101 10 [1,3,0,8,9,7,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128655⟩, True.intro⟩, step128656⟩, True.intro⟩, step128657⟩, True.intro⟩
  decide +kernel

theorem step128658 : Forces 13 101 11 [1,3,0,8,0,7,9,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step128659 : Forces 13 101 11 [1,3,10,8,0,7,9,5,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step203063 : Forces 13 101 12 [1,3,0,8,10,7,9,5,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step203064 : Forces 13 101 12 [1,3,11,8,10,7,9,5,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step203065 : Forces 13 101 12 [1,3,0,8,10,7,9,5,11,6,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step203066 : Forces 13 101 12 [1,3,0,8,10,7,9,5,0,6,11,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step128660 : Forces 13 101 11 [1,3,0,8,10,7,9,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step203063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203065⟩, True.intro⟩, step203066⟩, True.intro⟩
  decide +kernel

theorem step128661 : Forces 13 101 11 [1,3,0,8,0,7,9,5,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step128662 : Forces 13 101 11 [1,3,0,8,0,7,9,5,0,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step70890 : Forces 13 101 10 [1,3,0,8,0,7,9,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128659⟩, True.intro⟩, step128660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128661⟩, True.intro⟩, step128662⟩, True.intro⟩
  decide +kernel

theorem step70891 : Forces 13 101 10 [1,3,0,8,0,7,0,5,9,6,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step128663 : Forces 13 101 11 [1,3,0,8,0,7,0,5,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step128664 : Forces 13 101 11 [1,3,10,8,0,7,0,5,0,6,9,2] [] Required := by
  refine priced 10001 [(227,p 0x1929282241cc3462902946),(455,p 0xc94941120e61a2948),(227,p 0xc9494111ce61a2948),(2046,p 0x99294111ce61a2948),(227,p 0x992940f1ce61a2948)] ?_
  decide +kernel

theorem step128665 : Forces 13 101 11 [1,3,0,8,10,7,0,5,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step128666 : Forces 13 101 11 [1,3,0,8,0,7,10,5,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step128667 : Forces 13 101 11 [1,3,0,8,0,7,0,5,10,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step70892 : Forces 13 101 10 [1,3,0,8,0,7,0,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step128663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128664⟩, True.intro⟩, step128665⟩, True.intro⟩, step128666⟩, True.intro⟩, step128667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33037 : Forces 13 101 9 [1,3,0,8,0,7,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step70887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70888⟩, True.intro⟩, step70889⟩, True.intro⟩, step70890⟩, True.intro⟩, step70891⟩, True.intro⟩, step70892⟩, True.intro⟩
  decide +kernel

theorem step70893 : Forces 13 101 10 [1,3,0,0,8,7,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step128668 : Forces 13 101 11 [1,3,9,0,8,7,0,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step128669 : Forces 13 101 11 [1,3,9,10,8,7,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step128670 : Forces 13 101 11 [1,3,9,0,8,7,10,5,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step128671 : Forces 13 101 11 [1,3,9,0,8,7,0,5,10,6,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step128672 : Forces 13 101 11 [1,3,9,0,8,7,0,5,0,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step70894 : Forces 13 101 10 [1,3,9,0,8,7,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128669⟩, True.intro⟩, True.intro⟩, step128670⟩, True.intro⟩, step128671⟩, True.intro⟩, step128672⟩, True.intro⟩
  decide +kernel

theorem step128673 : Forces 13 101 11 [1,3,0,9,8,7,0,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step128674 : Forces 13 101 11 [1,3,10,9,8,7,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step128675 : Forces 13 101 11 [1,3,0,9,8,7,10,5,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step128676 : Forces 13 101 11 [1,3,0,9,8,7,0,5,10,6,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step203067 : Forces 13 101 12 [1,3,0,9,8,7,0,5,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step203068 : Forces 13 101 12 [1,3,11,9,8,7,0,5,0,6,10,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step203069 : Forces 13 101 12 [1,3,0,9,8,7,11,5,0,6,10,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step203070 : Forces 13 101 12 [1,3,0,9,8,7,0,5,11,6,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step128677 : Forces 13 101 11 [1,3,0,9,8,7,0,5,0,6,10,2] [] Required := by
  refine splitGap ?_ step203067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203069⟩, True.intro⟩, step203070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70895 : Forces 13 101 10 [1,3,0,9,8,7,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128675⟩, True.intro⟩, step128676⟩, True.intro⟩, step128677⟩, True.intro⟩
  decide +kernel

theorem step128678 : Forces 13 101 11 [1,3,0,0,8,7,9,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step128679 : Forces 13 101 11 [1,3,10,0,8,7,9,5,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step203071 : Forces 13 101 12 [1,3,0,10,8,7,9,5,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step203072 : Forces 13 101 12 [1,3,11,10,8,7,9,5,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step203073 : Forces 13 101 12 [1,3,0,10,8,7,9,5,11,6,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step293822 : Forces 13 101 13 [1,3,0,10,8,7,9,5,0,6,11,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step293823 : Forces 13 101 13 [1,3,12,10,8,7,9,5,0,6,11,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step293824 : Forces 13 101 13 [1,3,0,10,8,7,9,5,12,6,11,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step203074 : Forces 13 101 12 [1,3,0,10,8,7,9,5,0,6,11,2] [] Required := by
  refine splitGap ?_ step293822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128680 : Forces 13 101 11 [1,3,0,10,8,7,9,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step203071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203073⟩, True.intro⟩, step203074⟩, True.intro⟩
  decide +kernel

theorem step128681 : Forces 13 101 11 [1,3,0,0,8,7,9,5,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step128682 : Forces 13 101 11 [1,3,0,0,8,7,9,5,0,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step70896 : Forces 13 101 10 [1,3,0,0,8,7,9,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128679⟩, step128680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128681⟩, True.intro⟩, step128682⟩, True.intro⟩
  decide +kernel

theorem step70897 : Forces 13 101 10 [1,3,0,0,8,7,0,5,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step70898 : Forces 13 101 10 [1,3,0,0,8,7,0,5,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step33038 : Forces 13 101 9 [1,3,0,0,8,7,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step70893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70894⟩, step70895⟩, True.intro⟩, True.intro⟩, step70896⟩, True.intro⟩, step70897⟩, True.intro⟩, step70898⟩, True.intro⟩
  decide +kernel

theorem step70899 : Forces 13 101 10 [1,3,0,0,0,7,8,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step70900 : Forces 13 101 10 [1,3,9,0,0,7,8,5,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step128683 : Forces 13 101 11 [1,3,0,9,0,7,8,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step128684 : Forces 13 101 11 [1,3,10,9,0,7,8,5,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step203075 : Forces 13 101 12 [1,3,0,9,10,7,8,5,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step203076 : Forces 13 101 12 [1,3,11,9,10,7,8,5,0,6,0,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step203077 : Forces 13 101 12 [1,3,0,9,10,7,8,5,11,6,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step203078 : Forces 13 101 12 [1,3,0,9,10,7,8,5,0,6,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step128685 : Forces 13 101 11 [1,3,0,9,10,7,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step203075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203077⟩, True.intro⟩, step203078⟩, True.intro⟩
  decide +kernel

theorem step128686 : Forces 13 101 11 [1,3,0,9,0,7,8,5,10,6,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step203079 : Forces 13 101 12 [1,3,0,9,0,7,8,5,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step203080 : Forces 13 101 12 [1,3,11,9,0,7,8,5,0,6,10,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step203081 : Forces 13 101 12 [1,3,0,9,11,7,8,5,0,6,10,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step203082 : Forces 13 101 12 [1,3,0,9,0,7,8,5,11,6,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step128687 : Forces 13 101 11 [1,3,0,9,0,7,8,5,0,6,10,2] [] Required := by
  refine splitGap ?_ step203079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203080⟩, True.intro⟩, step203081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70901 : Forces 13 101 10 [1,3,0,9,0,7,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128684⟩, True.intro⟩, step128685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128686⟩, True.intro⟩, step128687⟩, True.intro⟩
  decide +kernel

theorem step128688 : Forces 13 101 11 [1,3,0,0,9,7,8,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step128689 : Forces 13 101 11 [1,3,10,0,9,7,8,5,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step203083 : Forces 13 101 12 [1,3,0,10,9,7,8,5,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step203084 : Forces 13 101 12 [1,3,11,10,9,7,8,5,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step203085 : Forces 13 101 12 [1,3,0,10,9,7,8,5,11,6,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step203086 : Forces 13 101 12 [1,3,0,10,9,7,8,5,0,6,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step128690 : Forces 13 101 11 [1,3,0,10,9,7,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step203083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203085⟩, True.intro⟩, step203086⟩, True.intro⟩
  decide +kernel

theorem step128691 : Forces 13 101 11 [1,3,0,0,9,7,8,5,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step128692 : Forces 13 101 11 [1,3,0,0,9,7,8,5,0,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step70902 : Forces 13 101 10 [1,3,0,0,9,7,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128689⟩, step128690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128691⟩, True.intro⟩, step128692⟩, True.intro⟩
  decide +kernel

theorem step70903 : Forces 13 101 10 [1,3,0,0,0,7,8,5,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step70904 : Forces 13 101 10 [1,3,0,0,0,7,8,5,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step33039 : Forces 13 101 9 [1,3,0,0,0,7,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step70899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70900⟩, step70901⟩, step70902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70903⟩, True.intro⟩, step70904⟩, True.intro⟩
  decide +kernel

theorem step33040 : Forces 13 101 9 [1,3,0,0,0,7,0,5,8,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a862d231682a49cc44d34518828c2),(1,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step70905 : Forces 13 101 10 [1,3,0,0,0,7,0,5,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step70906 : Forces 13 101 10 [1,3,9,0,0,7,0,5,0,6,8,2] [] Required := by
  refine priced 9 [(1,p 0xa94941120e61a58841842082102),(1,p 0x2a4a504473986922106),(2,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step203087 : Forces 13 101 12 [1,3,0,9,0,7,0,5,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step203088 : Forces 13 101 12 [1,3,11,9,0,7,0,5,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step293825 : Forces 13 101 13 [1,3,0,9,11,7,0,5,0,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step293826 : Forces 13 101 13 [1,3,12,9,11,7,0,5,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step372208 : Forces 13 101 14 [1,3,0,9,11,7,12,5,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step372209 : Forces 13 101 14 [1,3,13,9,11,7,12,5,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step372210 : Forces 13 101 14 [1,3,0,9,11,7,12,5,13,6,8,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step293827 : Forces 13 101 13 [1,3,0,9,11,7,12,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step372208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293828 : Forces 13 101 13 [1,3,0,9,11,7,0,5,12,6,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step203089 : Forces 13 101 12 [1,3,0,9,11,7,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step293825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293827⟩, True.intro⟩, step293828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203090 : Forces 13 101 12 [1,3,0,9,0,7,11,5,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step203091 : Forces 13 101 12 [1,3,0,9,0,7,0,5,11,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step128693 : Forces 13 101 11 [1,3,0,9,0,7,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step203087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203088⟩, True.intro⟩, step203089⟩, True.intro⟩, step203090⟩, True.intro⟩, step203091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70907 : Forces 13 101 10 [1,3,0,9,0,7,0,5,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step128693
  decide +kernel

theorem step70908 : Forces 13 101 10 [1,3,0,0,9,7,0,5,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step70909 : Forces 13 101 10 [1,3,0,0,0,7,9,5,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step70910 : Forces 13 101 10 [1,3,0,0,0,7,0,5,9,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step33041 : Forces 13 101 9 [1,3,0,0,0,7,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step70905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70906⟩, step70907⟩, step70908⟩, True.intro⟩, step70909⟩, True.intro⟩, step70910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14623 : Forces 13 101 8 [1,3,0,0,0,7,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step33035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33036⟩, step33037⟩, step33038⟩, True.intro⟩, step33039⟩, True.intro⟩, step33040⟩, True.intro⟩, step33041⟩, True.intro⟩
  decide +kernel

end Pure13L101
