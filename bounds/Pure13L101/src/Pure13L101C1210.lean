import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36858 : Forces 13 101 9 [1,4,0,0,0,3,0,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step36859 : Forces 13 101 9 [1,4,8,0,0,3,0,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step138055 : Forces 13 101 11 [1,4,0,8,0,3,0,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138056 : Forces 13 101 11 [1,4,10,8,0,3,0,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step138057 : Forces 13 101 11 [1,4,0,8,10,3,0,0,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step138058 : Forces 13 101 11 [1,4,0,8,0,3,10,0,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step214934 : Forces 13 101 12 [1,4,0,8,0,3,0,10,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214935 : Forces 13 101 12 [1,4,11,8,0,3,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step307578 : Forces 13 101 13 [1,4,0,8,11,3,0,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step307579 : Forces 13 101 13 [1,4,12,8,11,3,0,10,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a5044739839ca),(1,p 0x52523c739839ca),(2,p 0xa4a439ce)] ?_
  decide +kernel

theorem step307580 : Forces 13 101 13 [1,4,0,8,11,3,12,10,0,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step307581 : Forces 13 101 13 [1,4,0,8,11,3,0,10,12,6,7,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step214936 : Forces 13 101 12 [1,4,0,8,11,3,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step307578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307580⟩, True.intro⟩, step307581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307582 : Forces 13 101 13 [1,4,0,8,0,3,11,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step307583 : Forces 13 101 13 [1,4,12,8,0,3,11,10,0,6,7,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step307584 : Forces 13 101 13 [1,4,0,8,12,3,11,10,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step447060 : Forces 13 101 17 [1,4,0,8,0,3,11,10,12,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step447061 : Forces 13 101 17 [1,4,16,8,0,3,11,10,12,6,7,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step447062 : Forces 13 101 17 [1,4,0,8,16,3,11,10,12,6,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step439229 : Forces 13 101 16 [1,4,0,8,0,3,11,10,12,6,7,2] [] Required := by
  refine splitGap ?_ step447060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447061⟩, True.intro⟩, step447062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419912 : Forces 13 101 15 [1,4,0,8,0,3,11,10,12,6,7,2] [] Required := by
  refine advance 9 12 ?_ step439229
  decide +kernel

theorem step379984 : Forces 13 101 14 [1,4,0,8,0,3,11,10,12,6,7,2] [] Required := by
  refine advance 5 7 ?_ step419912
  decide +kernel

theorem step307585 : Forces 13 101 13 [1,4,0,8,0,3,11,10,12,6,7,2] [] Required := by
  refine advance 9 11 ?_ step379984
  decide +kernel

theorem step214937 : Forces 13 101 12 [1,4,0,8,0,3,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step307582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307583⟩, True.intro⟩, step307584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307586 : Forces 13 101 13 [1,4,0,8,0,3,0,10,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307587 : Forces 13 101 13 [1,4,12,8,0,3,0,10,11,6,7,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step307588 : Forces 13 101 13 [1,4,0,8,12,3,0,10,11,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step307589 : Forces 13 101 13 [1,4,0,8,0,3,12,10,11,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step214938 : Forces 13 101 12 [1,4,0,8,0,3,0,10,11,6,7,2] [] Required := by
  refine splitGap ?_ step307586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307587⟩, True.intro⟩, step307588⟩, True.intro⟩, step307589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138059 : Forces 13 101 11 [1,4,0,8,0,3,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step214934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214935⟩, True.intro⟩, step214936⟩, True.intro⟩, step214937⟩, True.intro⟩, step214938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214939 : Forces 13 101 12 [1,4,0,8,0,3,0,0,10,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214940 : Forces 13 101 12 [1,4,11,8,0,3,0,0,10,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step214941 : Forces 13 101 12 [1,4,0,8,11,3,0,0,10,6,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] ?_
  decide +kernel

theorem step214942 : Forces 13 101 12 [1,4,0,8,0,3,11,0,10,6,7,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e21061e314824418820c2),(834,p 0x2a420e21061e314824418820c2),(833,p 0x8420314a)] ?_
  decide +kernel

theorem step307590 : Forces 13 101 13 [1,4,0,8,0,3,0,11,10,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307591 : Forces 13 101 13 [1,4,12,8,0,3,0,11,10,6,7,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step307592 : Forces 13 101 13 [1,4,0,8,12,3,0,11,10,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step307593 : Forces 13 101 13 [1,4,0,8,0,3,12,11,10,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step214943 : Forces 13 101 12 [1,4,0,8,0,3,0,11,10,6,7,2] [] Required := by
  refine splitGap ?_ step307590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307591⟩, True.intro⟩, step307592⟩, True.intro⟩, step307593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138060 : Forces 13 101 11 [1,4,0,8,0,3,0,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step214939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214940⟩, True.intro⟩, step214941⟩, True.intro⟩, step214942⟩, step214943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77841 : Forces 13 101 10 [1,4,0,8,0,3,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step138055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138056⟩, True.intro⟩, step138057⟩, True.intro⟩, step138058⟩, step138059⟩, step138060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36860 : Forces 13 101 9 [1,4,0,8,0,3,0,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step77841
  decide +kernel

theorem step138061 : Forces 13 101 11 [1,4,0,0,8,3,0,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step138062 : Forces 13 101 11 [1,4,10,0,8,3,0,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step138063 : Forces 13 101 11 [1,4,0,10,8,3,0,0,0,6,7,2] [] Required := by
  refine priced 4 [(1,p 0x2a89e39cc1c318818c2),(1,p 0x4d13c739818c6),(1,p 0x264210),(1,p 0x4210)] ?_
  decide +kernel

theorem step138064 : Forces 13 101 11 [1,4,0,0,8,3,10,0,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step307594 : Forces 13 101 13 [1,4,0,0,8,3,0,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step307595 : Forces 13 101 13 [1,4,12,0,8,3,0,10,0,6,7,2] [] Required := by
  refine priced 2 [(1,p 0x52523c73982108)] ?_
  decide +kernel

theorem step419913 : Forces 13 101 15 [1,4,0,12,8,3,0,10,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step419914 : Forces 13 101 15 [1,4,14,12,8,3,0,10,0,6,7,2] [] Required := by
  refine priced 2 [(1,p 0x25291e39cc),(1,p 0x4a52)] ?_
  decide +kernel

theorem step419915 : Forces 13 101 15 [1,4,0,12,8,3,14,10,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step419916 : Forces 13 101 15 [1,4,0,12,8,3,0,10,14,6,7,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step379985 : Forces 13 101 14 [1,4,0,12,8,3,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step419913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419915⟩, True.intro⟩, step419916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307596 : Forces 13 101 13 [1,4,0,12,8,3,0,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step379985
  decide +kernel

theorem step307597 : Forces 13 101 13 [1,4,0,0,8,3,12,10,0,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step419917 : Forces 13 101 15 [1,4,0,0,8,3,0,10,12,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step419918 : Forces 13 101 15 [1,4,14,0,8,3,0,10,12,6,7,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step419919 : Forces 13 101 15 [1,4,0,14,8,3,0,10,12,6,7,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step419920 : Forces 13 101 15 [1,4,0,0,8,3,14,10,12,6,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step379986 : Forces 13 101 14 [1,4,0,0,8,3,0,10,12,6,7,2] [] Required := by
  refine splitGap ?_ step419917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419918⟩, step419919⟩, True.intro⟩, True.intro⟩, step419920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307598 : Forces 13 101 13 [1,4,0,0,8,3,0,10,12,6,7,2] [] Required := by
  refine advance 9 11 ?_ step379986
  decide +kernel

theorem step214944 : Forces 13 101 12 [1,4,0,0,8,3,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step307594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307595⟩, step307596⟩, True.intro⟩, True.intro⟩, step307597⟩, True.intro⟩, step307598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138065 : Forces 13 101 11 [1,4,0,0,8,3,0,10,0,6,7,2] [] Required := by
  refine advance 4 6 ?_ step214944
  decide +kernel

theorem step138066 : Forces 13 101 11 [1,4,0,0,8,3,0,0,10,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x55120e60e728d1c318818c2),(2,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step77842 : Forces 13 101 10 [1,4,0,0,8,3,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step138061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138062⟩, step138063⟩, True.intro⟩, True.intro⟩, step138064⟩, step138065⟩, step138066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36861 : Forces 13 101 9 [1,4,0,0,8,3,0,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step77842
  decide +kernel

theorem step138067 : Forces 13 101 11 [1,4,0,0,0,3,8,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step138068 : Forces 13 101 11 [1,4,10,0,0,3,8,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step307599 : Forces 13 101 13 [1,4,0,10,0,3,8,0,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step307600 : Forces 13 101 13 [1,4,12,10,0,3,8,0,0,6,7,2] [] Required := by
  refine priced 10002 [(1429,p 0xca64a0e21061e3148),(1428,p 0x4c8420314a)] ?_
  decide +kernel

theorem step307601 : Forces 13 101 13 [1,4,0,10,12,3,8,0,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step419921 : Forces 13 101 15 [1,4,0,10,0,3,8,12,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step419922 : Forces 13 101 15 [1,4,14,10,0,3,8,12,0,6,7,2] [] Required := by
  refine priced 2 [(1,p 0x94a4314a),(1,p 0x4a52)] ?_
  decide +kernel

theorem step419923 : Forces 13 101 15 [1,4,0,10,14,3,8,12,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step419924 : Forces 13 101 15 [1,4,0,10,0,3,8,12,14,6,7,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step379987 : Forces 13 101 14 [1,4,0,10,0,3,8,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step419921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419922⟩, True.intro⟩, step419923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307602 : Forces 13 101 13 [1,4,0,10,0,3,8,12,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step379987
  decide +kernel

theorem step419925 : Forces 13 101 15 [1,4,0,10,0,3,8,0,12,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step419926 : Forces 13 101 15 [1,4,14,10,0,3,8,0,12,6,7,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step419927 : Forces 13 101 15 [1,4,0,10,14,3,8,0,12,6,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step419928 : Forces 13 101 15 [1,4,0,10,0,3,8,14,12,6,7,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step379988 : Forces 13 101 14 [1,4,0,10,0,3,8,0,12,6,7,2] [] Required := by
  refine splitGap ?_ step419925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419926⟩, True.intro⟩, step419927⟩, True.intro⟩, True.intro⟩, step419928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307603 : Forces 13 101 13 [1,4,0,10,0,3,8,0,12,6,7,2] [] Required := by
  refine advance 9 11 ?_ step379988
  decide +kernel

theorem step214945 : Forces 13 101 12 [1,4,0,10,0,3,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step307599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307600⟩, True.intro⟩, step307601⟩, True.intro⟩, True.intro⟩, step307602⟩, step307603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138069 : Forces 13 101 11 [1,4,0,10,0,3,8,0,0,6,7,2] [] Required := by
  refine advance 5 7 ?_ step214945
  decide +kernel

theorem step138070 : Forces 13 101 11 [1,4,0,0,10,3,8,0,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step138071 : Forces 13 101 11 [1,4,0,0,0,3,8,10,0,6,7,2] [] Required := by
  refine priced 4 [(1,p 0x52523491c318818c2),(1,p 0x94a469218c6),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step138072 : Forces 13 101 11 [1,4,0,0,0,3,8,0,10,6,7,2] [] Required := by
  refine priced 2 [(1,p 0x842069218c6),(1,p 0x21081218c6)] ?_
  decide +kernel

theorem step77843 : Forces 13 101 10 [1,4,0,0,0,3,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step138067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138068⟩, step138069⟩, step138070⟩, True.intro⟩, True.intro⟩, step138071⟩, step138072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36862 : Forces 13 101 9 [1,4,0,0,0,3,8,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step77843
  decide +kernel

theorem step138073 : Forces 13 101 11 [1,4,0,0,0,3,0,8,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step138074 : Forces 13 101 11 [1,4,10,0,0,3,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step214946 : Forces 13 101 12 [1,4,0,10,0,3,0,8,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214947 : Forces 13 101 12 [1,4,11,10,0,3,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step307604 : Forces 13 101 13 [1,4,0,10,11,3,0,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step307605 : Forces 13 101 13 [1,4,12,10,11,3,0,8,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step307606 : Forces 13 101 13 [1,4,0,10,11,3,12,8,0,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step447063 : Forces 13 101 17 [1,4,0,10,11,3,0,8,12,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step447064 : Forces 13 101 17 [1,4,16,10,11,3,0,8,12,6,7,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step447065 : Forces 13 101 17 [1,4,0,10,11,3,16,8,12,6,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step439230 : Forces 13 101 16 [1,4,0,10,11,3,0,8,12,6,7,2] [] Required := by
  refine splitGap ?_ step447063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419929 : Forces 13 101 15 [1,4,0,10,11,3,0,8,12,6,7,2] [] Required := by
  refine advance 9 12 ?_ step439230
  decide +kernel

theorem step379989 : Forces 13 101 14 [1,4,0,10,11,3,0,8,12,6,7,2] [] Required := by
  refine advance 4 6 ?_ step419929
  decide +kernel

theorem step307607 : Forces 13 101 13 [1,4,0,10,11,3,0,8,12,6,7,2] [] Required := by
  refine advance 9 11 ?_ step379989
  decide +kernel

theorem step214948 : Forces 13 101 12 [1,4,0,10,11,3,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step307604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307606⟩, True.intro⟩, step307607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307608 : Forces 13 101 13 [1,4,0,10,0,3,11,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step307609 : Forces 13 101 13 [1,4,12,10,0,3,11,8,0,6,7,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step307610 : Forces 13 101 13 [1,4,0,10,12,3,11,8,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step307611 : Forces 13 101 13 [1,4,0,10,0,3,11,8,12,6,7,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step214949 : Forces 13 101 12 [1,4,0,10,0,3,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step307608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307609⟩, True.intro⟩, step307610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214950 : Forces 13 101 12 [1,4,0,10,0,3,0,8,11,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step138075 : Forces 13 101 11 [1,4,0,10,0,3,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step214946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214947⟩, True.intro⟩, step214948⟩, True.intro⟩, step214949⟩, True.intro⟩, step214950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138076 : Forces 13 101 11 [1,4,0,0,10,3,0,8,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step138077 : Forces 13 101 11 [1,4,0,0,0,3,10,8,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step138078 : Forces 13 101 11 [1,4,0,0,0,3,0,8,10,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step77844 : Forces 13 101 10 [1,4,0,0,0,3,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step138073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138074⟩, step138075⟩, step138076⟩, True.intro⟩, step138077⟩, True.intro⟩, step138078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36863 : Forces 13 101 9 [1,4,0,0,0,3,0,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step77844
  decide +kernel

theorem step36864 : Forces 13 101 9 [1,4,0,0,0,3,0,0,8,6,7,2] [] Required := by
  refine priced 10000 [(833,p 0xaa641cc3cd24418820c2),(834,p 0xaa241cc3cd24318818c2),(416,p 0x99e39cc34d24318818c2)] ?_
  decide +kernel

theorem step16467 : Forces 13 101 8 [1,4,0,0,0,3,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step36858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36859⟩, step36860⟩, step36861⟩, True.intro⟩, step36862⟩, step36863⟩, step36864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16468 : Forces 13 101 8 [1,4,0,0,0,3,0,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step77845 : Forces 13 101 10 [1,4,7,0,0,3,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62278a41852082902),(1,p 0x6594d320e61e68841842082102),(1,p 0x6534d11ce61a2908)] ?_
  decide +kernel

theorem step77846 : Forces 13 101 10 [1,4,7,9,0,3,0,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step77847 : Forces 13 101 10 [1,4,7,0,9,3,0,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step77848 : Forces 13 101 10 [1,4,7,0,0,3,9,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step138079 : Forces 13 101 11 [1,4,7,0,0,3,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step138080 : Forces 13 101 11 [1,4,7,10,0,3,0,9,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step138081 : Forces 13 101 11 [1,4,7,0,10,3,0,9,0,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a4a523c73982108),(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step138082 : Forces 13 101 11 [1,4,7,0,0,3,10,9,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a06922106),(1,p 0x1525291a2108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step379990 : Forces 13 101 14 [1,4,7,0,0,3,0,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step419930 : Forces 13 101 15 [1,4,7,13,0,3,0,9,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step439231 : Forces 13 101 16 [1,4,7,13,14,3,0,9,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step439232 : Forces 13 101 16 [1,4,7,13,14,3,15,9,10,0,6,2] [] Required := by
  refine collision 2 5 6 9 34 ?_
  decide +kernel

theorem step439233 : Forces 13 101 16 [1,4,7,13,14,3,0,9,10,15,6,2] [] Required := by
  refine collision 0 4 8 10 25 ?_
  decide +kernel

theorem step419931 : Forces 13 101 15 [1,4,7,13,14,3,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step439231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439232⟩, True.intro⟩, True.intro⟩, step439233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439234 : Forces 13 101 16 [1,4,7,13,0,3,14,9,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step447066 : Forces 13 101 17 [1,4,7,13,15,3,14,9,10,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step447067 : Forces 13 101 17 [1,4,7,13,15,3,14,9,10,16,6,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step439235 : Forces 13 101 16 [1,4,7,13,15,3,14,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step447066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439236 : Forces 13 101 16 [1,4,7,13,0,3,14,9,10,15,6,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step419932 : Forces 13 101 15 [1,4,7,13,0,3,14,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step439234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419933 : Forces 13 101 15 [1,4,7,13,0,3,0,9,10,14,6,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step379991 : Forces 13 101 14 [1,4,7,13,0,3,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step419930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419931⟩, True.intro⟩, step419932⟩, True.intro⟩, True.intro⟩, step419933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379992 : Forces 13 101 14 [1,4,7,0,13,3,0,9,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step379993 : Forces 13 101 14 [1,4,7,0,0,3,13,9,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step379994 : Forces 13 101 14 [1,4,7,0,0,3,0,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step307612 : Forces 13 101 13 [1,4,7,0,0,3,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step379990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379991⟩, step379992⟩, True.intro⟩, step379993⟩, True.intro⟩, True.intro⟩, step379994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214951 : Forces 13 101 12 [1,4,7,0,0,3,0,9,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step307612
  decide +kernel

theorem step138083 : Forces 13 101 11 [1,4,7,0,0,3,0,9,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step214951
  decide +kernel

theorem step138084 : Forces 13 101 11 [1,4,7,0,0,3,0,9,0,10,6,2] [] Required := by
  refine priced 10000 [(909,p 0xa9294111ce61a58841842082102),(455,p 0x2a4a504473986922106),(1363,p 0x2a4a503c73986922106),(1364,p 0x12948f1ce61a2108),(454,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step77849 : Forces 13 101 10 [1,4,7,0,0,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step138079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138080⟩, step138081⟩, True.intro⟩, step138082⟩, True.intro⟩, step138083⟩, step138084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138085 : Forces 13 101 11 [1,4,7,0,0,3,0,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step138086 : Forces 13 101 11 [1,4,7,10,0,3,0,0,9,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x16a5133c7398314a)] ?_
  decide +kernel

theorem step138087 : Forces 13 101 11 [1,4,7,0,10,3,0,0,9,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x529444f1ce6122106),(1,p 0x14a5113c73982108),(1,p 0x14a5084202108),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step138088 : Forces 13 101 11 [1,4,7,0,0,3,10,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step379995 : Forces 13 101 14 [1,4,7,0,0,3,0,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step419934 : Forces 13 101 15 [1,4,7,13,0,3,0,10,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step439237 : Forces 13 101 16 [1,4,7,13,14,3,0,10,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step439238 : Forces 13 101 16 [1,4,7,13,14,3,15,10,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 34 ?_
  decide +kernel

theorem step439239 : Forces 13 101 16 [1,4,7,13,14,3,0,10,9,15,6,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step419935 : Forces 13 101 15 [1,4,7,13,14,3,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step439237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439238⟩, True.intro⟩, True.intro⟩, step439239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419936 : Forces 13 101 15 [1,4,7,13,0,3,14,10,9,0,6,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step419937 : Forces 13 101 15 [1,4,7,13,0,3,0,10,9,14,6,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step379996 : Forces 13 101 14 [1,4,7,13,0,3,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step419934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419935⟩, True.intro⟩, step419936⟩, True.intro⟩, True.intro⟩, step419937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379997 : Forces 13 101 14 [1,4,7,0,13,3,0,10,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step379998 : Forces 13 101 14 [1,4,7,0,0,3,13,10,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step379999 : Forces 13 101 14 [1,4,7,0,0,3,0,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step307613 : Forces 13 101 13 [1,4,7,0,0,3,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step379995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379996⟩, step379997⟩, True.intro⟩, step379998⟩, True.intro⟩, True.intro⟩, step379999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214952 : Forces 13 101 12 [1,4,7,0,0,3,0,10,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step307613
  decide +kernel

theorem step138089 : Forces 13 101 11 [1,4,7,0,0,3,0,10,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step214952
  decide +kernel

theorem step138090 : Forces 13 101 11 [1,4,7,0,0,3,0,0,9,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x133c73986922106)] ?_
  decide +kernel

theorem step77850 : Forces 13 101 10 [1,4,7,0,0,3,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step138085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138086⟩, step138087⟩, True.intro⟩, step138088⟩, step138089⟩, True.intro⟩, step138090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77851 : Forces 13 101 10 [1,4,7,0,0,3,0,0,0,9,6,2] [] Required := by
  refine priced 8 [(1,p 0x5534473986922106),(1,p 0x5533c73986922106),(1,p 0x1344f1ce61a2108),(1,p 0x4d11ce71a2108)] ?_
  decide +kernel

theorem step36865 : Forces 13 101 9 [1,4,7,0,0,3,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step77845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77846⟩, step77847⟩, True.intro⟩, step77848⟩, step77849⟩, step77850⟩, step77851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16469 : Forces 13 101 8 [1,4,7,0,0,3,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step36865
  decide +kernel

end Pure13L101
