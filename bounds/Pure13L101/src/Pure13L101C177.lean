import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24496 : Forces 13 101 9 [1,2,0,6,0,0,0,0,0,7,5,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step24497 : Forces 13 101 9 [1,2,8,6,0,0,0,0,0,7,5,4] [] Required := by
  refine collision 1 4 9 12 16 ?_
  decide +kernel

theorem step106215 : Forces 13 101 11 [1,2,0,6,8,0,0,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step106216 : Forces 13 101 11 [1,2,10,6,8,0,0,0,0,7,5,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step171579 : Forces 13 101 12 [1,2,0,6,8,10,0,0,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step171580 : Forces 13 101 12 [1,2,11,6,8,10,0,0,0,7,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step171581 : Forces 13 101 12 [1,2,0,6,8,10,11,0,0,7,5,4] [] Required := by
  refine priced 10000 [(1111,p 0x1954841c420c2c518828c2),(3333,p 0x264210),(1112,p 0x4210)] ?_
  decide +kernel

theorem step351734 : Forces 13 101 14 [1,2,0,6,8,10,0,11,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351735 : Forces 13 101 14 [1,2,13,6,8,10,0,11,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351736 : Forces 13 101 14 [1,2,0,6,8,10,13,11,0,7,5,4] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step351737 : Forces 13 101 14 [1,2,0,6,8,10,0,11,13,7,5,4] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step259353 : Forces 13 101 13 [1,2,0,6,8,10,0,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step351734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351736⟩, True.intro⟩, step351737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171582 : Forces 13 101 12 [1,2,0,6,8,10,0,11,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259353
  decide +kernel

theorem step171583 : Forces 13 101 12 [1,2,0,6,8,10,0,0,11,7,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step106217 : Forces 13 101 11 [1,2,0,6,8,10,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step171579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171581⟩, step171582⟩, step171583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171584 : Forces 13 101 12 [1,2,0,6,8,0,10,0,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171585 : Forces 13 101 12 [1,2,11,6,8,0,10,0,0,7,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step171586 : Forces 13 101 12 [1,2,0,6,8,11,10,0,0,7,5,4] [] Required := by
  refine priced 10000 [(1111,p 0x1954841c420c2c518828c2),(3333,p 0x264210),(1112,p 0x4210)] ?_
  decide +kernel

theorem step351738 : Forces 13 101 14 [1,2,0,6,8,0,10,11,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351739 : Forces 13 101 14 [1,2,13,6,8,0,10,11,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351740 : Forces 13 101 14 [1,2,0,6,8,13,10,11,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step351741 : Forces 13 101 14 [1,2,0,6,8,0,10,11,13,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step259354 : Forces 13 101 13 [1,2,0,6,8,0,10,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step351738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351739⟩, True.intro⟩, True.intro⟩, step351740⟩, True.intro⟩, True.intro⟩, step351741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171587 : Forces 13 101 12 [1,2,0,6,8,0,10,11,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259354
  decide +kernel

theorem step171588 : Forces 13 101 12 [1,2,0,6,8,0,10,0,11,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step106218 : Forces 13 101 11 [1,2,0,6,8,0,10,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step171584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171585⟩, True.intro⟩, True.intro⟩, step171586⟩, True.intro⟩, step171587⟩, step171588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171589 : Forces 13 101 12 [1,2,0,6,8,0,0,10,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step171590 : Forces 13 101 12 [1,2,11,6,8,0,0,10,0,7,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step351742 : Forces 13 101 14 [1,2,0,6,8,11,0,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351743 : Forces 13 101 14 [1,2,13,6,8,11,0,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432653 : Forces 13 101 16 [1,2,0,6,8,11,13,10,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432654 : Forces 13 101 16 [1,2,15,6,8,11,13,10,0,7,5,4] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step432655 : Forces 13 101 16 [1,2,0,6,8,11,13,10,15,7,5,4] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step405152 : Forces 13 101 15 [1,2,0,6,8,11,13,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step432653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351744 : Forces 13 101 14 [1,2,0,6,8,11,13,10,0,7,5,4] [] Required := by
  refine advance 3 5 ?_ step405152
  decide +kernel

theorem step351745 : Forces 13 101 14 [1,2,0,6,8,11,0,10,13,7,5,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step259355 : Forces 13 101 13 [1,2,0,6,8,11,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step351742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351744⟩, True.intro⟩, step351745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171591 : Forces 13 101 12 [1,2,0,6,8,11,0,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259355
  decide +kernel

theorem step351746 : Forces 13 101 14 [1,2,0,6,8,0,11,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351747 : Forces 13 101 14 [1,2,13,6,8,0,11,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351748 : Forces 13 101 14 [1,2,0,6,8,13,11,10,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step351749 : Forces 13 101 14 [1,2,0,6,8,0,11,10,13,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step259356 : Forces 13 101 13 [1,2,0,6,8,0,11,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step351746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351747⟩, True.intro⟩, True.intro⟩, step351748⟩, True.intro⟩, True.intro⟩, step351749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171592 : Forces 13 101 12 [1,2,0,6,8,0,11,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259356
  decide +kernel

theorem step171593 : Forces 13 101 12 [1,2,0,6,8,0,0,10,11,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x1344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step106219 : Forces 13 101 11 [1,2,0,6,8,0,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step171589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171590⟩, True.intro⟩, True.intro⟩, step171591⟩, step171592⟩, True.intro⟩, step171593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106220 : Forces 13 101 11 [1,2,0,6,8,0,0,0,10,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step54953 : Forces 13 101 10 [1,2,0,6,8,0,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step106215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106216⟩, True.intro⟩, True.intro⟩, step106217⟩, step106218⟩, step106219⟩, step106220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24498 : Forces 13 101 9 [1,2,0,6,8,0,0,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step54953
  decide +kernel

theorem step106221 : Forces 13 101 11 [1,2,0,6,0,8,0,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106222 : Forces 13 101 11 [1,2,10,6,0,8,0,0,0,7,5,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step106223 : Forces 13 101 11 [1,2,0,6,10,8,0,0,0,7,5,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step171594 : Forces 13 101 12 [1,2,0,6,0,8,10,0,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step171595 : Forces 13 101 12 [1,2,11,6,0,8,10,0,0,7,5,4] [] Required := by
  refine priced 5 [(1,p 0xca6420e21061e3148),(1,p 0x4210)] ?_
  decide +kernel

theorem step351750 : Forces 13 101 14 [1,2,0,6,11,8,10,0,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step351751 : Forces 13 101 14 [1,2,13,6,11,8,10,0,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step405153 : Forces 13 101 15 [1,2,0,6,11,8,10,13,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405154 : Forces 13 101 15 [1,2,14,6,11,8,10,13,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step432656 : Forces 13 101 16 [1,2,0,6,11,8,10,13,14,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step432657 : Forces 13 101 16 [1,2,15,6,11,8,10,13,14,7,5,4] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step405155 : Forces 13 101 15 [1,2,0,6,11,8,10,13,14,7,5,4] [] Required := by
  refine splitGap ?_ step432656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351752 : Forces 13 101 14 [1,2,0,6,11,8,10,13,0,7,5,4] [] Required := by
  refine splitGap ?_ step405153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351753 : Forces 13 101 14 [1,2,0,6,11,8,10,0,13,7,5,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step259357 : Forces 13 101 13 [1,2,0,6,11,8,10,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step351750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351752⟩, step351753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171596 : Forces 13 101 12 [1,2,0,6,11,8,10,0,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259357
  decide +kernel

theorem step351754 : Forces 13 101 14 [1,2,0,6,0,8,10,11,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351755 : Forces 13 101 14 [1,2,13,6,0,8,10,11,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351756 : Forces 13 101 14 [1,2,0,6,13,8,10,11,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step351757 : Forces 13 101 14 [1,2,0,6,0,8,10,11,13,7,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step259358 : Forces 13 101 13 [1,2,0,6,0,8,10,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step351754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351755⟩, True.intro⟩, step351756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171597 : Forces 13 101 12 [1,2,0,6,0,8,10,11,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259358
  decide +kernel

theorem step171598 : Forces 13 101 12 [1,2,0,6,0,8,10,0,11,7,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step106224 : Forces 13 101 11 [1,2,0,6,0,8,10,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step171594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171595⟩, True.intro⟩, step171596⟩, True.intro⟩, True.intro⟩, step171597⟩, step171598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171599 : Forces 13 101 12 [1,2,0,6,0,8,0,10,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step171600 : Forces 13 101 12 [1,2,11,6,0,8,0,10,0,7,5,4] [] Required := by
  refine priced 10000 [(769,p 0xc9694111ce61a3148),(2308,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step351758 : Forces 13 101 14 [1,2,0,6,11,8,0,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351759 : Forces 13 101 14 [1,2,13,6,11,8,0,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step405156 : Forces 13 101 15 [1,2,0,6,11,8,13,10,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405157 : Forces 13 101 15 [1,2,14,6,11,8,13,10,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405158 : Forces 13 101 15 [1,2,0,6,11,8,13,10,14,7,5,4] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step351760 : Forces 13 101 14 [1,2,0,6,11,8,13,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step405156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351761 : Forces 13 101 14 [1,2,0,6,11,8,0,10,13,7,5,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step259359 : Forces 13 101 13 [1,2,0,6,11,8,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step351758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351760⟩, True.intro⟩, step351761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171601 : Forces 13 101 12 [1,2,0,6,11,8,0,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259359
  decide +kernel

theorem step351762 : Forces 13 101 14 [1,2,0,6,0,8,11,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351763 : Forces 13 101 14 [1,2,13,6,0,8,11,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351764 : Forces 13 101 14 [1,2,0,6,13,8,11,10,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step351765 : Forces 13 101 14 [1,2,0,6,0,8,11,10,13,7,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step259360 : Forces 13 101 13 [1,2,0,6,0,8,11,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step351762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351763⟩, True.intro⟩, step351764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171602 : Forces 13 101 12 [1,2,0,6,0,8,11,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259360
  decide +kernel

theorem step171603 : Forces 13 101 12 [1,2,0,6,0,8,0,10,11,7,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106225 : Forces 13 101 11 [1,2,0,6,0,8,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step171599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171600⟩, True.intro⟩, step171601⟩, True.intro⟩, step171602⟩, True.intro⟩, step171603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106226 : Forces 13 101 11 [1,2,0,6,0,8,0,0,10,7,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x5511ce61a314824418820c2),(3333,p 0x44739c294a)] ?_
  decide +kernel

theorem step54954 : Forces 13 101 10 [1,2,0,6,0,8,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step106221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106222⟩, True.intro⟩, step106223⟩, True.intro⟩, step106224⟩, step106225⟩, step106226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24499 : Forces 13 101 9 [1,2,0,6,0,8,0,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step54954
  decide +kernel

theorem step106227 : Forces 13 101 11 [1,2,0,6,0,0,8,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step106228 : Forces 13 101 11 [1,2,10,6,0,0,8,0,0,7,5,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step106229 : Forces 13 101 11 [1,2,0,6,10,0,8,0,0,7,5,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step171604 : Forces 13 101 12 [1,2,0,6,0,10,8,0,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step171605 : Forces 13 101 12 [1,2,11,6,0,10,8,0,0,7,5,4] [] Required := by
  refine priced 5 [(1,p 0xca6420e21061e3148),(1,p 0x4210)] ?_
  decide +kernel

theorem step351766 : Forces 13 101 14 [1,2,0,6,11,10,8,0,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step351767 : Forces 13 101 14 [1,2,13,6,11,10,8,0,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351768 : Forces 13 101 14 [1,2,0,6,11,10,8,13,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step351769 : Forces 13 101 14 [1,2,0,6,11,10,8,0,13,7,5,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step259361 : Forces 13 101 13 [1,2,0,6,11,10,8,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step351766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351768⟩, step351769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171606 : Forces 13 101 12 [1,2,0,6,11,10,8,0,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259361
  decide +kernel

theorem step351770 : Forces 13 101 14 [1,2,0,6,0,10,8,11,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351771 : Forces 13 101 14 [1,2,13,6,0,10,8,11,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351772 : Forces 13 101 14 [1,2,0,6,13,10,8,11,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step351773 : Forces 13 101 14 [1,2,0,6,0,10,8,11,13,7,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step259362 : Forces 13 101 13 [1,2,0,6,0,10,8,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step351770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351771⟩, True.intro⟩, step351772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171607 : Forces 13 101 12 [1,2,0,6,0,10,8,11,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259362
  decide +kernel

theorem step171608 : Forces 13 101 12 [1,2,0,6,0,10,8,0,11,7,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step106230 : Forces 13 101 11 [1,2,0,6,0,10,8,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step171604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171605⟩, True.intro⟩, step171606⟩, True.intro⟩, True.intro⟩, step171607⟩, step171608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171609 : Forces 13 101 12 [1,2,0,6,0,0,8,10,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step171610 : Forces 13 101 12 [1,2,11,6,0,0,8,10,0,7,5,4] [] Required := by
  refine priced 3 [(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step351774 : Forces 13 101 14 [1,2,0,6,11,0,8,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351775 : Forces 13 101 14 [1,2,13,6,11,0,8,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step405159 : Forces 13 101 15 [1,2,0,6,11,13,8,10,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405160 : Forces 13 101 15 [1,2,14,6,11,13,8,10,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405161 : Forces 13 101 15 [1,2,0,6,11,13,8,10,14,7,5,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step351776 : Forces 13 101 14 [1,2,0,6,11,13,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step405159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405162 : Forces 13 101 15 [1,2,0,6,11,0,8,10,13,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405163 : Forces 13 101 15 [1,2,14,6,11,0,8,10,13,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405164 : Forces 13 101 15 [1,2,0,6,11,14,8,10,13,7,5,4] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step351777 : Forces 13 101 14 [1,2,0,6,11,0,8,10,13,7,5,4] [] Required := by
  refine splitGap ?_ step405162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405163⟩, True.intro⟩, True.intro⟩, step405164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259363 : Forces 13 101 13 [1,2,0,6,11,0,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step351774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351775⟩, True.intro⟩, True.intro⟩, step351776⟩, True.intro⟩, True.intro⟩, step351777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171611 : Forces 13 101 12 [1,2,0,6,11,0,8,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259363
  decide +kernel

theorem step351778 : Forces 13 101 14 [1,2,0,6,0,11,8,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351779 : Forces 13 101 14 [1,2,13,6,0,11,8,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351780 : Forces 13 101 14 [1,2,0,6,13,11,8,10,0,7,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step351781 : Forces 13 101 14 [1,2,0,6,0,11,8,10,13,7,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step259364 : Forces 13 101 13 [1,2,0,6,0,11,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step351778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351779⟩, True.intro⟩, step351780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171612 : Forces 13 101 12 [1,2,0,6,0,11,8,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259364
  decide +kernel

theorem step171613 : Forces 13 101 12 [1,2,0,6,0,0,8,10,11,7,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step106231 : Forces 13 101 11 [1,2,0,6,0,0,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step171609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171610⟩, True.intro⟩, step171611⟩, step171612⟩, True.intro⟩, True.intro⟩, step171613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171614 : Forces 13 101 12 [1,2,0,6,0,0,8,0,10,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step171615 : Forces 13 101 12 [1,2,11,6,0,0,8,0,10,7,5,4] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step171616 : Forces 13 101 12 [1,2,0,6,11,0,8,0,10,7,5,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step171617 : Forces 13 101 12 [1,2,0,6,0,11,8,0,10,7,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step171618 : Forces 13 101 12 [1,2,0,6,0,0,8,11,10,7,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step106232 : Forces 13 101 11 [1,2,0,6,0,0,8,0,10,7,5,4] [] Required := by
  refine splitGap ?_ step171614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171615⟩, True.intro⟩, step171616⟩, step171617⟩, True.intro⟩, step171618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54955 : Forces 13 101 10 [1,2,0,6,0,0,8,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step106227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106228⟩, True.intro⟩, step106229⟩, step106230⟩, True.intro⟩, step106231⟩, step106232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24500 : Forces 13 101 9 [1,2,0,6,0,0,8,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step54955
  decide +kernel

theorem step106233 : Forces 13 101 11 [1,2,0,6,0,0,0,8,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step106234 : Forces 13 101 11 [1,2,10,6,0,0,0,8,0,7,5,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step106235 : Forces 13 101 11 [1,2,0,6,10,0,0,8,0,7,5,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step171619 : Forces 13 101 12 [1,2,0,6,0,10,0,8,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step171620 : Forces 13 101 12 [1,2,11,6,0,10,0,8,0,7,5,4] [] Required := by
  refine priced 10000 [(769,p 0xc9694111ce61a3148),(2308,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step351782 : Forces 13 101 14 [1,2,0,6,11,10,0,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351783 : Forces 13 101 14 [1,2,13,6,11,10,0,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351784 : Forces 13 101 14 [1,2,0,6,11,10,13,8,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step351785 : Forces 13 101 14 [1,2,0,6,11,10,0,8,13,7,5,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step259365 : Forces 13 101 13 [1,2,0,6,11,10,0,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step351782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351784⟩, True.intro⟩, step351785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171621 : Forces 13 101 12 [1,2,0,6,11,10,0,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259365
  decide +kernel

theorem step351786 : Forces 13 101 14 [1,2,0,6,0,10,11,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351787 : Forces 13 101 14 [1,2,13,6,0,10,11,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351788 : Forces 13 101 14 [1,2,0,6,13,10,11,8,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step351789 : Forces 13 101 14 [1,2,0,6,0,10,11,8,13,7,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step259366 : Forces 13 101 13 [1,2,0,6,0,10,11,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step351786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351787⟩, True.intro⟩, step351788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171622 : Forces 13 101 12 [1,2,0,6,0,10,11,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259366
  decide +kernel

theorem step171623 : Forces 13 101 12 [1,2,0,6,0,10,0,8,11,7,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106236 : Forces 13 101 11 [1,2,0,6,0,10,0,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step171619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171620⟩, True.intro⟩, step171621⟩, True.intro⟩, step171622⟩, True.intro⟩, step171623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171624 : Forces 13 101 12 [1,2,0,6,0,0,10,8,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step171625 : Forces 13 101 12 [1,2,11,6,0,0,10,8,0,7,5,4] [] Required := by
  refine priced 3 [(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step351790 : Forces 13 101 14 [1,2,0,6,11,0,10,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351791 : Forces 13 101 14 [1,2,13,6,11,0,10,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step405165 : Forces 13 101 15 [1,2,0,6,11,13,10,8,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405166 : Forces 13 101 15 [1,2,14,6,11,13,10,8,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405167 : Forces 13 101 15 [1,2,0,6,11,13,10,8,14,7,5,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step351792 : Forces 13 101 14 [1,2,0,6,11,13,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step405165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405168 : Forces 13 101 15 [1,2,0,6,11,0,10,8,13,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405169 : Forces 13 101 15 [1,2,14,6,11,0,10,8,13,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405170 : Forces 13 101 15 [1,2,0,6,11,14,10,8,13,7,5,4] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step351793 : Forces 13 101 14 [1,2,0,6,11,0,10,8,13,7,5,4] [] Required := by
  refine splitGap ?_ step405168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405169⟩, True.intro⟩, True.intro⟩, step405170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259367 : Forces 13 101 13 [1,2,0,6,11,0,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step351790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351791⟩, True.intro⟩, True.intro⟩, step351792⟩, True.intro⟩, True.intro⟩, step351793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171626 : Forces 13 101 12 [1,2,0,6,11,0,10,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259367
  decide +kernel

theorem step351794 : Forces 13 101 14 [1,2,0,6,0,11,10,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351795 : Forces 13 101 14 [1,2,13,6,0,11,10,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step405171 : Forces 13 101 15 [1,2,0,6,13,11,10,8,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405172 : Forces 13 101 15 [1,2,14,6,13,11,10,8,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405173 : Forces 13 101 15 [1,2,0,6,13,11,10,8,14,7,5,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step351796 : Forces 13 101 14 [1,2,0,6,13,11,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step405171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351797 : Forces 13 101 14 [1,2,0,6,0,11,10,8,13,7,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step259368 : Forces 13 101 13 [1,2,0,6,0,11,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step351794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351795⟩, True.intro⟩, step351796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171627 : Forces 13 101 12 [1,2,0,6,0,11,10,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259368
  decide +kernel

theorem step171628 : Forces 13 101 12 [1,2,0,6,0,0,10,8,11,7,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step106237 : Forces 13 101 11 [1,2,0,6,0,0,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step171624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171625⟩, True.intro⟩, step171626⟩, step171627⟩, True.intro⟩, True.intro⟩, step171628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106238 : Forces 13 101 11 [1,2,0,6,0,0,0,8,10,7,5,4] [] Required := by
  refine priced 10000 [(667,p 0x269a239482c518828c2),(666,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step54956 : Forces 13 101 10 [1,2,0,6,0,0,0,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step106233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106234⟩, True.intro⟩, step106235⟩, step106236⟩, step106237⟩, True.intro⟩, step106238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24501 : Forces 13 101 9 [1,2,0,6,0,0,0,8,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step54956
  decide +kernel

theorem step24502 : Forces 13 101 9 [1,2,0,6,0,0,0,0,8,7,5,4] [] Required := by
  refine priced 9998 [(370,p 0xba689e39482c518828c2),(741,p 0xba689e314824418820c2),(370,p 0xba679e314824418820c2),(1112,p 0x79a294a)] ?_
  decide +kernel

theorem step11044 : Forces 13 101 8 [1,2,0,6,0,0,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step24496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24497⟩, True.intro⟩, step24498⟩, step24499⟩, step24500⟩, step24501⟩, step24502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11045 : Forces 13 101 8 [1,2,0,0,6,0,0,0,0,0,5,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step11046 : Forces 13 101 8 [1,2,7,0,6,0,0,0,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

end Pure13L101
