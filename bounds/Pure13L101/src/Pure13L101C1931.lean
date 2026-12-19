import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step95243 : Forces 13 101 10 [3,1,0,0,0,5,0,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step95244 : Forces 13 101 10 [3,1,9,0,0,5,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step159727 : Forces 13 101 11 [3,1,0,9,0,5,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159728 : Forces 13 101 11 [3,1,10,9,0,5,0,0,0,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x134d11ce61a2948)] ?_
  decide +kernel

theorem step159729 : Forces 13 101 11 [3,1,0,9,10,5,0,0,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step159730 : Forces 13 101 11 [3,1,0,9,0,5,10,0,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step243993 : Forces 13 101 12 [3,1,0,9,0,5,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243994 : Forces 13 101 12 [3,1,11,9,0,5,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step339847 : Forces 13 101 13 [3,1,0,9,11,5,0,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step339848 : Forces 13 101 13 [3,1,12,9,11,5,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430229 : Forces 13 101 15 [3,1,0,9,11,5,12,10,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430230 : Forces 13 101 15 [3,1,14,9,11,5,12,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430231 : Forces 13 101 15 [3,1,0,9,11,5,12,10,14,7,6,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step399040 : Forces 13 101 14 [3,1,0,9,11,5,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step430229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339849 : Forces 13 101 13 [3,1,0,9,11,5,12,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step399040
  decide +kernel

theorem step339850 : Forces 13 101 13 [3,1,0,9,11,5,0,10,12,7,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step243995 : Forces 13 101 12 [3,1,0,9,11,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step339847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339849⟩, True.intro⟩, step339850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339851 : Forces 13 101 13 [3,1,0,9,0,5,11,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339852 : Forces 13 101 13 [3,1,12,9,0,5,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step339853 : Forces 13 101 13 [3,1,0,9,12,5,11,10,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step430232 : Forces 13 101 15 [3,1,0,9,0,5,11,10,12,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430233 : Forces 13 101 15 [3,1,14,9,0,5,11,10,12,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430234 : Forces 13 101 15 [3,1,0,9,14,5,11,10,12,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step399041 : Forces 13 101 14 [3,1,0,9,0,5,11,10,12,7,6,2] [] Required := by
  refine splitGap ?_ step430232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430233⟩, True.intro⟩, step430234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339854 : Forces 13 101 13 [3,1,0,9,0,5,11,10,12,7,6,2] [] Required := by
  refine advance 9 11 ?_ step399041
  decide +kernel

theorem step243996 : Forces 13 101 12 [3,1,0,9,0,5,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step339851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339852⟩, True.intro⟩, step339853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339855 : Forces 13 101 13 [3,1,0,9,0,5,0,10,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step339856 : Forces 13 101 13 [3,1,12,9,0,5,0,10,11,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step339857 : Forces 13 101 13 [3,1,0,9,12,5,0,10,11,7,6,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step339858 : Forces 13 101 13 [3,1,0,9,0,5,12,10,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step243997 : Forces 13 101 12 [3,1,0,9,0,5,0,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step339855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339856⟩, True.intro⟩, step339857⟩, True.intro⟩, step339858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159731 : Forces 13 101 11 [3,1,0,9,0,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step243993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243994⟩, True.intro⟩, step243995⟩, True.intro⟩, step243996⟩, True.intro⟩, step243997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159732 : Forces 13 101 11 [3,1,0,9,0,5,0,0,10,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x55120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step95245 : Forces 13 101 10 [3,1,0,9,0,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step159727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159728⟩, True.intro⟩, step159729⟩, True.intro⟩, step159730⟩, step159731⟩, step159732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159733 : Forces 13 101 11 [3,1,0,0,9,5,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step159734 : Forces 13 101 11 [3,1,10,0,9,5,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step243998 : Forces 13 101 12 [3,1,0,10,9,5,0,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step243999 : Forces 13 101 12 [3,1,11,10,9,5,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step244000 : Forces 13 101 12 [3,1,0,10,9,5,11,0,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x1321080e18c4),(1,p 0x264210)] ?_
  decide +kernel

theorem step339859 : Forces 13 101 13 [3,1,0,10,9,5,0,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step339860 : Forces 13 101 13 [3,1,12,10,9,5,0,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step339861 : Forces 13 101 13 [3,1,0,10,9,5,12,11,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x25290e18c4),(1,p 0x4a52)] ?_
  decide +kernel

theorem step339862 : Forces 13 101 13 [3,1,0,10,9,5,0,11,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step244001 : Forces 13 101 12 [3,1,0,10,9,5,0,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step339859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339861⟩, True.intro⟩, step339862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244002 : Forces 13 101 12 [3,1,0,10,9,5,0,0,11,7,6,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step159735 : Forces 13 101 11 [3,1,0,10,9,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step243998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244000⟩, step244001⟩, step244002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159736 : Forces 13 101 11 [3,1,0,0,9,5,10,0,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step244003 : Forces 13 101 12 [3,1,0,0,9,5,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step244004 : Forces 13 101 12 [3,1,11,0,9,5,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step339863 : Forces 13 101 13 [3,1,0,11,9,5,0,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step339864 : Forces 13 101 13 [3,1,12,11,9,5,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step449003 : Forces 13 101 17 [3,1,0,11,9,5,12,10,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449004 : Forces 13 101 17 [3,1,16,11,9,5,12,10,0,7,6,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step449005 : Forces 13 101 17 [3,1,0,11,9,5,12,10,16,7,6,2] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step443625 : Forces 13 101 16 [3,1,0,11,9,5,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step449003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430235 : Forces 13 101 15 [3,1,0,11,9,5,12,10,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step443625
  decide +kernel

theorem step399042 : Forces 13 101 14 [3,1,0,11,9,5,12,10,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step430235
  decide +kernel

theorem step339865 : Forces 13 101 13 [3,1,0,11,9,5,12,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step399042
  decide +kernel

theorem step339866 : Forces 13 101 13 [3,1,0,11,9,5,0,10,12,7,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step244005 : Forces 13 101 12 [3,1,0,11,9,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step339863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339865⟩, True.intro⟩, step339866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244006 : Forces 13 101 12 [3,1,0,0,9,5,11,10,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x14948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step339867 : Forces 13 101 13 [3,1,0,0,9,5,0,10,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step339868 : Forces 13 101 13 [3,1,12,0,9,5,0,10,11,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step339869 : Forces 13 101 13 [3,1,0,12,9,5,0,10,11,7,6,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step339870 : Forces 13 101 13 [3,1,0,0,9,5,12,10,11,7,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step244007 : Forces 13 101 12 [3,1,0,0,9,5,0,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step339867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339868⟩, step339869⟩, True.intro⟩, True.intro⟩, step339870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159737 : Forces 13 101 11 [3,1,0,0,9,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step244003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244004⟩, step244005⟩, True.intro⟩, True.intro⟩, step244006⟩, True.intro⟩, step244007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159738 : Forces 13 101 11 [3,1,0,0,9,5,0,0,10,7,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2),(1667,p 0x4210)] ?_
  decide +kernel

theorem step95246 : Forces 13 101 10 [3,1,0,0,9,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step159733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159734⟩, step159735⟩, True.intro⟩, True.intro⟩, step159736⟩, step159737⟩, step159738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159739 : Forces 13 101 11 [3,1,0,0,0,5,9,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step159740 : Forces 13 101 11 [3,1,10,0,0,5,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step244008 : Forces 13 101 12 [3,1,0,10,0,5,9,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step244009 : Forces 13 101 12 [3,1,11,10,0,5,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step244010 : Forces 13 101 12 [3,1,0,10,11,5,9,0,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x1321080e18c4),(1,p 0x264210)] ?_
  decide +kernel

theorem step339871 : Forces 13 101 13 [3,1,0,10,0,5,9,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339872 : Forces 13 101 13 [3,1,12,10,0,5,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step449006 : Forces 13 101 17 [3,1,0,10,12,5,9,11,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449007 : Forces 13 101 17 [3,1,16,10,12,5,9,11,0,7,6,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step449008 : Forces 13 101 17 [3,1,0,10,12,5,9,11,16,7,6,2] [] Required := by
  refine collision 3 6 7 9 27 ?_
  decide +kernel

theorem step443626 : Forces 13 101 16 [3,1,0,10,12,5,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step449006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430236 : Forces 13 101 15 [3,1,0,10,12,5,9,11,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step443626
  decide +kernel

theorem step399043 : Forces 13 101 14 [3,1,0,10,12,5,9,11,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step430236
  decide +kernel

theorem step339873 : Forces 13 101 13 [3,1,0,10,12,5,9,11,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step399043
  decide +kernel

theorem step339874 : Forces 13 101 13 [3,1,0,10,0,5,9,11,12,7,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step244011 : Forces 13 101 12 [3,1,0,10,0,5,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step339871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339872⟩, True.intro⟩, step339873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244012 : Forces 13 101 12 [3,1,0,10,0,5,9,0,11,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step159741 : Forces 13 101 11 [3,1,0,10,0,5,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step244008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244009⟩, True.intro⟩, step244010⟩, True.intro⟩, True.intro⟩, step244011⟩, step244012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159742 : Forces 13 101 11 [3,1,0,0,10,5,9,0,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step244013 : Forces 13 101 12 [3,1,0,0,0,5,9,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step244014 : Forces 13 101 12 [3,1,11,0,0,5,9,10,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step339875 : Forces 13 101 13 [3,1,0,11,0,5,9,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339876 : Forces 13 101 13 [3,1,12,11,0,5,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step339877 : Forces 13 101 13 [3,1,0,11,12,5,9,10,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x25290e18c4),(1,p 0x4a52)] ?_
  decide +kernel

theorem step339878 : Forces 13 101 13 [3,1,0,11,0,5,9,10,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step244015 : Forces 13 101 12 [3,1,0,11,0,5,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step339875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339876⟩, True.intro⟩, step339877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244016 : Forces 13 101 12 [3,1,0,0,11,5,9,10,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x14948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step244017 : Forces 13 101 12 [3,1,0,0,0,5,9,10,11,7,6,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step159743 : Forces 13 101 11 [3,1,0,0,0,5,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step244013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244014⟩, step244015⟩, step244016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159744 : Forces 13 101 11 [3,1,0,0,0,5,9,0,10,7,6,2] [] Required := by
  refine priced 8 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x21081a48e18c4),(1,p 0x2108162108)] ?_
  decide +kernel

theorem step95247 : Forces 13 101 10 [3,1,0,0,0,5,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step159739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159740⟩, step159741⟩, step159742⟩, True.intro⟩, True.intro⟩, step159743⟩, step159744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159745 : Forces 13 101 11 [3,1,0,0,0,5,0,9,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step159746 : Forces 13 101 11 [3,1,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10000 [(435,p 0xc94941120e61a68841842082102),(435,p 0xa92941120e61a68841842082102),(434,p 0xa92941120e61a58841842082102),(1087,p 0xa9294111ce61a2108),(1522,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step244018 : Forces 13 101 12 [3,1,0,10,0,5,0,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step244019 : Forces 13 101 12 [3,1,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step339879 : Forces 13 101 13 [3,1,0,10,11,5,0,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step339880 : Forces 13 101 13 [3,1,12,10,11,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step339881 : Forces 13 101 13 [3,1,0,10,11,5,12,9,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step339882 : Forces 13 101 13 [3,1,0,10,11,5,0,9,12,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step244020 : Forces 13 101 12 [3,1,0,10,11,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step339879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339881⟩, True.intro⟩, step339882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339883 : Forces 13 101 13 [3,1,0,10,0,5,11,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339884 : Forces 13 101 13 [3,1,12,10,0,5,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430237 : Forces 13 101 15 [3,1,0,10,12,5,11,9,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430238 : Forces 13 101 15 [3,1,14,10,12,5,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430239 : Forces 13 101 15 [3,1,0,10,12,5,11,9,14,7,6,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step399044 : Forces 13 101 14 [3,1,0,10,12,5,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step430237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339885 : Forces 13 101 13 [3,1,0,10,12,5,11,9,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step399044
  decide +kernel

theorem step339886 : Forces 13 101 13 [3,1,0,10,0,5,11,9,12,7,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step244021 : Forces 13 101 12 [3,1,0,10,0,5,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step339883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339884⟩, True.intro⟩, step339885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244022 : Forces 13 101 12 [3,1,0,10,0,5,0,9,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step159747 : Forces 13 101 11 [3,1,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step244018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244019⟩, True.intro⟩, step244020⟩, True.intro⟩, step244021⟩, True.intro⟩, step244022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159748 : Forces 13 101 11 [3,1,0,0,10,5,0,9,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step159749 : Forces 13 101 11 [3,1,0,0,0,5,10,9,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step159750 : Forces 13 101 11 [3,1,0,0,0,5,0,9,10,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step95248 : Forces 13 101 10 [3,1,0,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step159745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159746⟩, step159747⟩, step159748⟩, True.intro⟩, step159749⟩, True.intro⟩, step159750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95249 : Forces 13 101 10 [3,1,0,0,0,5,0,0,9,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46422 : Forces 13 101 9 [3,1,0,0,0,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step95243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95244⟩, step95245⟩, step95246⟩, True.intro⟩, step95247⟩, step95248⟩, step95249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20346 : Forces 13 101 8 [3,1,0,0,0,5,0,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step46422
  decide +kernel

theorem step9175 : Forces 13 101 7 [3,1,0,0,0,0,5,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb2c92839344f2c518828c2),(1,p 0x32cb299283913cd24418820c2),(1,p 0x32ca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step9176 : Forces 13 101 7 [3,1,6,0,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x1965954a41c9a268a41852082902),(834,p 0x6554c84207962108),(1666,p 0x6554c84206962108),(834,p 0x5294)] ?_
  decide +kernel

theorem step20347 : Forces 13 101 8 [3,1,0,6,0,0,5,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step20348 : Forces 13 101 8 [3,1,7,6,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4d11ca40a51852882942),(1,p 0x196594c941c89e3148),(1,p 0x196534c841c79a2948)] ?_
  decide +kernel

theorem step46423 : Forces 13 101 9 [3,1,0,6,7,0,5,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831439882c518828c2),(1,p 0xcb2ca64a0e447314318824418820c2),(1,p 0x6594d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step46424 : Forces 13 101 9 [3,1,8,6,7,0,5,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step46425 : Forces 13 101 9 [3,1,0,6,7,8,5,0,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step46426 : Forces 13 101 9 [3,1,0,6,7,0,5,8,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step46427 : Forces 13 101 9 [3,1,0,6,7,0,5,0,8,0,0,2] [] Required := by
  refine priced 10001 [(90,p 0x659314932620e54931449883c718830c2),(451,p 0x659314932520e4c831439882c518828c2),(585,p 0x65931492a4a0e44731439882c518820c2),(225,p 0x64a528318c)] ?_
  decide +kernel

theorem step46428 : Forces 13 101 9 [3,1,0,6,7,0,5,0,0,8,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8cb2520e4c831441882c518828c2),(833,p 0x64c5a8caa520e44831439882c518828c2),(278,p 0x18b5894a4318c),(278,p 0xc5ac318c)] ?_
  decide +kernel

theorem step95250 : Forces 13 101 10 [3,1,0,6,7,0,5,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95251 : Forces 13 101 10 [3,1,9,6,7,0,5,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95252 : Forces 13 101 10 [3,1,0,6,7,9,5,0,0,0,8,2] [] Required := by
  refine priced 10001 [(417,p 0x1965931071483094144a083c718838c2),(416,p 0xcb2a928388418420a2c518828c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step95253 : Forces 13 101 10 [3,1,0,6,7,0,5,9,0,0,8,2] [] Required := by
  refine priced 9999 [(444,p 0x1964c4a0524e4c831441882c518828c2),(223,p 0x1964a4a0524e44831441882c518828c2),(222,p 0x1964a4a0524e44831439882c518828c2),(222,p 0x1964a4a04a4e44831439882c518828c2),(445,p 0x5294)] ?_
  decide +kernel

theorem step95254 : Forces 13 101 10 [3,1,0,6,7,0,5,0,9,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c831439882c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step244023 : Forces 13 101 12 [3,1,0,6,7,0,5,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244024 : Forces 13 101 12 [3,1,11,6,7,0,5,0,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step339887 : Forces 13 101 13 [3,1,0,6,7,11,5,0,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step339888 : Forces 13 101 13 [3,1,12,6,7,11,5,0,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step339889 : Forces 13 101 13 [3,1,0,6,7,11,5,12,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step339890 : Forces 13 101 13 [3,1,0,6,7,11,5,0,12,9,8,2] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step244025 : Forces 13 101 12 [3,1,0,6,7,11,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step339887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339889⟩, step339890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244026 : Forces 13 101 12 [3,1,0,6,7,0,5,11,0,9,8,2] [] Required := by
  refine priced 10000 [(556,p 0x64b4a0524e4c831441882c518828c2),(555,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step339891 : Forces 13 101 13 [3,1,0,6,7,0,5,0,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step339892 : Forces 13 101 13 [3,1,12,6,7,0,5,0,11,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step339893 : Forces 13 101 13 [3,1,0,6,7,12,5,0,11,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step339894 : Forces 13 101 13 [3,1,0,6,7,0,5,12,11,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step244027 : Forces 13 101 12 [3,1,0,6,7,0,5,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step339891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339892⟩, True.intro⟩, True.intro⟩, step339893⟩, True.intro⟩, step339894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159751 : Forces 13 101 11 [3,1,0,6,7,0,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step244023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244024⟩, True.intro⟩, True.intro⟩, step244025⟩, True.intro⟩, step244026⟩, step244027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95255 : Forces 13 101 10 [3,1,0,6,7,0,5,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step159751
  decide +kernel

theorem step46429 : Forces 13 101 9 [3,1,0,6,7,0,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step95250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95251⟩, True.intro⟩, True.intro⟩, step95252⟩, True.intro⟩, step95253⟩, step95254⟩, step95255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20349 : Forces 13 101 8 [3,1,0,6,7,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step46423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46424⟩, True.intro⟩, True.intro⟩, step46425⟩, True.intro⟩, step46426⟩, step46427⟩, step46428⟩, step46429⟩, True.intro⟩
  decide +kernel

theorem step46430 : Forces 13 101 9 [3,1,0,6,0,7,5,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step46431 : Forces 13 101 9 [3,1,8,6,0,7,5,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step46432 : Forces 13 101 9 [3,1,0,6,8,7,5,0,0,0,0,2] [] Required := by
  refine priced 33 [(1,p 0x659659290714830941442083c718838c2),(3,p 0x196594c941c420c24418820c2),(2,p 0xcaa9a2420e)] ?_
  decide +kernel

theorem step95256 : Forces 13 101 10 [3,1,0,6,0,7,5,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step95257 : Forces 13 101 10 [3,1,9,6,0,7,5,8,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step95258 : Forces 13 101 10 [3,1,0,6,9,7,5,8,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c2c518828c2),(1,p 0x6596494a04a4e24418820c2),(1,p 0x32ca64a501c318818c2)] ?_
  decide +kernel

theorem step95259 : Forces 13 101 10 [3,1,0,6,0,7,5,8,9,0,0,2] [] Required := by
  refine priced 9996 [(103,p 0x32c98a48c520628e31462a494844818838c2),(35,p 0x32c98a48c520628e2d4626494844818838c2),(103,p 0x32c98a48c520628e2d4626494834618830c2),(1069,p 0x65931491e314824418820c2)] ?_
  decide +kernel

theorem step95260 : Forces 13 101 10 [3,1,0,6,0,7,5,8,0,9,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464a4a0524e25262241482c518820c2),(535,p 0x3262d464a4a0524e252622394824418820c2),(893,p 0x19316a2a4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step159752 : Forces 13 101 11 [3,1,0,6,0,7,5,8,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step159753 : Forces 13 101 11 [3,1,10,6,0,7,5,8,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159754 : Forces 13 101 11 [3,1,0,6,10,7,5,8,0,0,9,2] [] Required := by
  refine priced 9999 [(159,p 0xcb26250312718930a4944a4844818840c2),(317,p 0x659312818938a4984a4a34618830c2),(1111,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step159755 : Forces 13 101 11 [3,1,0,6,0,7,5,8,10,0,9,2] [] Required := by
  refine priced 10004 [(263,p 0xc98a48c520628e294626414834618830c2),(176,p 0x64c5246290294722394824418820c2),(965,p 0x32529229481e314824418820c2)] ?_
  decide +kernel

theorem step430240 : Forces 13 101 15 [3,1,0,6,0,7,5,8,0,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step430241 : Forces 13 101 15 [3,1,14,6,0,7,5,8,0,10,9,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step430242 : Forces 13 101 15 [3,1,0,6,14,7,5,8,0,10,9,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step443627 : Forces 13 101 16 [3,1,0,6,0,7,5,8,14,10,9,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step443628 : Forces 13 101 16 [3,1,15,6,0,7,5,8,14,10,9,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step443629 : Forces 13 101 16 [3,1,0,6,15,7,5,8,14,10,9,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step430243 : Forces 13 101 15 [3,1,0,6,0,7,5,8,14,10,9,2] [] Required := by
  refine splitGap ?_ step443627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443628⟩, True.intro⟩, step443629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399045 : Forces 13 101 14 [3,1,0,6,0,7,5,8,0,10,9,2] [] Required := by
  refine splitGap ?_ step430240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430241⟩, True.intro⟩, step430242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339895 : Forces 13 101 13 [3,1,0,6,0,7,5,8,0,10,9,2] [] Required := by
  refine advance 6 8 ?_ step399045
  decide +kernel

theorem step244028 : Forces 13 101 12 [3,1,0,6,0,7,5,8,0,10,9,2] [] Required := by
  refine advance 5 7 ?_ step339895
  decide +kernel

theorem step159756 : Forces 13 101 11 [3,1,0,6,0,7,5,8,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step244028
  decide +kernel

theorem step95261 : Forces 13 101 10 [3,1,0,6,0,7,5,8,0,0,9,2] [] Required := by
  refine splitGap ?_ step159752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159753⟩, True.intro⟩, step159754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159755⟩, step159756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46433 : Forces 13 101 9 [3,1,0,6,0,7,5,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step95256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95257⟩, True.intro⟩, step95258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95259⟩, step95260⟩, step95261⟩, True.intro⟩
  decide +kernel

theorem step46434 : Forces 13 101 9 [3,1,0,6,0,7,5,0,8,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step95262 : Forces 13 101 10 [3,1,0,6,0,7,5,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step95263 : Forces 13 101 10 [3,1,9,6,0,7,5,0,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step95264 : Forces 13 101 10 [3,1,0,6,9,7,5,0,0,8,0,2] [] Required := by
  refine priced 33 [(1,p 0x3262d4659290714830941442083c718838c2),(2,p 0x19316a32a928388418420a24418820c2),(1,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step159757 : Forces 13 101 11 [3,1,0,6,0,7,5,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159758 : Forces 13 101 11 [3,1,10,6,0,7,5,9,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step159759 : Forces 13 101 11 [3,1,0,6,10,7,5,9,0,8,0,2] [] Required := by
  refine priced 10004 [(222,p 0x19316a326250312718930a4944a4844818838c2),(445,p 0xc98b519312814938a4984a4a3c718830c2)] ?_
  decide +kernel

theorem step159760 : Forces 13 101 11 [3,1,0,6,0,7,5,9,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step159761 : Forces 13 101 11 [3,1,0,6,0,7,5,9,0,8,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step95265 : Forces 13 101 10 [3,1,0,6,0,7,5,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step159757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159758⟩, True.intro⟩, step159759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159760⟩, True.intro⟩, step159761⟩, True.intro⟩
  decide +kernel

theorem step95266 : Forces 13 101 10 [3,1,0,6,0,7,5,0,9,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step159762 : Forces 13 101 11 [3,1,0,6,0,7,5,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step159763 : Forces 13 101 11 [3,1,10,6,0,7,5,0,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159764 : Forces 13 101 11 [3,1,0,6,10,7,5,0,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step399046 : Forces 13 101 14 [3,1,0,6,0,7,5,10,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399047 : Forces 13 101 14 [3,1,13,6,0,7,5,10,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step399048 : Forces 13 101 14 [3,1,0,6,13,7,5,10,0,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step399049 : Forces 13 101 14 [3,1,0,6,0,7,5,10,13,8,9,2] [] Required := by
  refine priced 10002 [(833,p 0x1e394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step339896 : Forces 13 101 13 [3,1,0,6,0,7,5,10,0,8,9,2] [] Required := by
  refine splitGap ?_ step399046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399047⟩, True.intro⟩, step399048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244029 : Forces 13 101 12 [3,1,0,6,0,7,5,10,0,8,9,2] [] Required := by
  refine advance 5 7 ?_ step339896
  decide +kernel

theorem step159765 : Forces 13 101 11 [3,1,0,6,0,7,5,10,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step244029
  decide +kernel

theorem step159766 : Forces 13 101 11 [3,1,0,6,0,7,5,0,10,8,9,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step95267 : Forces 13 101 10 [3,1,0,6,0,7,5,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step159762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159763⟩, True.intro⟩, step159764⟩, True.intro⟩, True.intro⟩, step159765⟩, step159766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46435 : Forces 13 101 9 [3,1,0,6,0,7,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step95262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95263⟩, True.intro⟩, step95264⟩, True.intro⟩, True.intro⟩, step95265⟩, step95266⟩, True.intro⟩, step95267⟩, True.intro⟩
  decide +kernel

theorem step95268 : Forces 13 101 10 [3,1,0,6,0,7,5,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step95269 : Forces 13 101 10 [3,1,9,6,0,7,5,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95270 : Forces 13 101 10 [3,1,0,6,9,7,5,0,0,0,8,2] [] Required := by
  refine priced 10001 [(417,p 0x1965931071483094144a083c718838c2),(416,p 0xcb2a928388418420a2c518828c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step244030 : Forces 13 101 12 [3,1,0,6,0,7,5,9,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step244031 : Forces 13 101 12 [3,1,11,6,0,7,5,9,0,0,8,2] [] Required := by
  refine collision 0 4 5 8 21 ?_
  decide +kernel

theorem step244032 : Forces 13 101 12 [3,1,0,6,11,7,5,9,0,0,8,2] [] Required := by
  refine priced 10005 [(667,p 0x659312818938a4984a4a3c718838c2),(1333,p 0x5294)] ?_
  decide +kernel

theorem step244033 : Forces 13 101 12 [3,1,0,6,0,7,5,9,11,0,8,2] [] Required := by
  refine priced 10002 [(556,p 0x326292294822394824418820c2),(555,p 0x32629229481e394824418820c2),(556,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step244034 : Forces 13 101 12 [3,1,0,6,0,7,5,9,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step159767 : Forces 13 101 11 [3,1,0,6,0,7,5,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step244030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244031⟩, True.intro⟩, step244032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244033⟩, step244034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95271 : Forces 13 101 10 [3,1,0,6,0,7,5,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159767
  decide +kernel

theorem step95272 : Forces 13 101 10 [3,1,0,6,0,7,5,0,9,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step244035 : Forces 13 101 12 [3,1,0,6,0,7,5,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step244036 : Forces 13 101 12 [3,1,11,6,0,7,5,0,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step244037 : Forces 13 101 12 [3,1,0,6,11,7,5,0,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step399050 : Forces 13 101 14 [3,1,0,6,0,7,5,11,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399051 : Forces 13 101 14 [3,1,13,6,0,7,5,11,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step399052 : Forces 13 101 14 [3,1,0,6,13,7,5,11,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step430244 : Forces 13 101 15 [3,1,0,6,0,7,5,11,13,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430245 : Forces 13 101 15 [3,1,14,6,0,7,5,11,13,9,8,2] [] Required := by
  refine collision 0 4 7 9 24 ?_
  decide +kernel

theorem step430246 : Forces 13 101 15 [3,1,0,6,14,7,5,11,13,9,8,2] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step399053 : Forces 13 101 14 [3,1,0,6,0,7,5,11,13,9,8,2] [] Required := by
  refine splitGap ?_ step430244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430245⟩, True.intro⟩, step430246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339897 : Forces 13 101 13 [3,1,0,6,0,7,5,11,0,9,8,2] [] Required := by
  refine splitGap ?_ step399050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399051⟩, True.intro⟩, step399052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244038 : Forces 13 101 12 [3,1,0,6,0,7,5,11,0,9,8,2] [] Required := by
  refine advance 5 7 ?_ step339897
  decide +kernel

theorem step244039 : Forces 13 101 12 [3,1,0,6,0,7,5,0,11,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step159768 : Forces 13 101 11 [3,1,0,6,0,7,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step244035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244036⟩, True.intro⟩, step244037⟩, True.intro⟩, True.intro⟩, step244038⟩, step244039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95273 : Forces 13 101 10 [3,1,0,6,0,7,5,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step159768
  decide +kernel

theorem step46436 : Forces 13 101 9 [3,1,0,6,0,7,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step95268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95269⟩, True.intro⟩, step95270⟩, True.intro⟩, True.intro⟩, step95271⟩, step95272⟩, step95273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20350 : Forces 13 101 8 [3,1,0,6,0,7,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step46430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46431⟩, True.intro⟩, step46432⟩, True.intro⟩, True.intro⟩, step46433⟩, step46434⟩, step46435⟩, step46436⟩, True.intro⟩
  decide +kernel

end Pure13L101
