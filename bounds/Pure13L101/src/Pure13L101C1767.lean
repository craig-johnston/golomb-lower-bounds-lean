import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44192 : Forces 13 101 9 [2,1,0,0,0,0,7,6,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step44193 : Forces 13 101 9 [2,1,8,0,0,0,7,6,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step154692 : Forces 13 101 11 [2,1,0,8,0,0,7,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step154693 : Forces 13 101 11 [2,1,10,8,0,0,7,6,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step236511 : Forces 13 101 12 [2,1,0,8,10,0,7,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step236512 : Forces 13 101 12 [2,1,11,8,10,0,7,6,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step236513 : Forces 13 101 12 [2,1,0,8,10,11,7,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step236514 : Forces 13 101 12 [2,1,0,8,10,0,7,6,11,0,4,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step332093 : Forces 13 101 13 [2,1,0,8,10,0,7,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step332094 : Forces 13 101 13 [2,1,12,8,10,0,7,6,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step428927 : Forces 13 101 15 [2,1,0,8,10,12,7,6,0,11,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428928 : Forces 13 101 15 [2,1,14,8,10,12,7,6,0,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step428929 : Forces 13 101 15 [2,1,0,8,10,12,7,6,14,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step395614 : Forces 13 101 14 [2,1,0,8,10,12,7,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step428927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332095 : Forces 13 101 13 [2,1,0,8,10,12,7,6,0,11,4,5] [] Required := by
  refine advance 6 8 ?_ step395614
  decide +kernel

theorem step332096 : Forces 13 101 13 [2,1,0,8,10,0,7,6,12,11,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step236515 : Forces 13 101 12 [2,1,0,8,10,0,7,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step332093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332094⟩, True.intro⟩, True.intro⟩, step332095⟩, True.intro⟩, True.intro⟩, step332096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154694 : Forces 13 101 11 [2,1,0,8,10,0,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step236511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236512⟩, True.intro⟩, True.intro⟩, step236513⟩, True.intro⟩, True.intro⟩, step236514⟩, step236515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236516 : Forces 13 101 12 [2,1,0,8,0,10,7,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step236517 : Forces 13 101 12 [2,1,11,8,0,10,7,6,0,0,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(3334,p 0x94a4294a)] ?_
  decide +kernel

theorem step332097 : Forces 13 101 13 [2,1,0,8,11,10,7,6,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step332098 : Forces 13 101 13 [2,1,12,8,11,10,7,6,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step332099 : Forces 13 101 13 [2,1,0,8,11,10,7,6,12,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332100 : Forces 13 101 13 [2,1,0,8,11,10,7,6,0,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step236518 : Forces 13 101 12 [2,1,0,8,11,10,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step332097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332099⟩, step332100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236519 : Forces 13 101 12 [2,1,0,8,0,10,7,6,11,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step332101 : Forces 13 101 13 [2,1,0,8,0,10,7,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332102 : Forces 13 101 13 [2,1,12,8,0,10,7,6,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step332103 : Forces 13 101 13 [2,1,0,8,12,10,7,6,0,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step332104 : Forces 13 101 13 [2,1,0,8,0,10,7,6,12,11,4,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step236520 : Forces 13 101 12 [2,1,0,8,0,10,7,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step332101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332102⟩, True.intro⟩, step332103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154695 : Forces 13 101 11 [2,1,0,8,0,10,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step236516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236517⟩, True.intro⟩, step236518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236519⟩, step236520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154696 : Forces 13 101 11 [2,1,0,8,0,0,7,6,10,0,4,5] [] Required := by
  refine priced 33 [(1,p 0x19314918a40b51c9a239482c518828c2),(2,p 0x19314916a40a51c9a239482c518828c2),(1,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step236521 : Forces 13 101 12 [2,1,0,8,0,0,7,6,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step236522 : Forces 13 101 12 [2,1,11,8,0,0,7,6,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step236523 : Forces 13 101 12 [2,1,0,8,11,0,7,6,0,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step332105 : Forces 13 101 13 [2,1,0,8,0,11,7,6,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332106 : Forces 13 101 13 [2,1,12,8,0,11,7,6,0,10,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step443162 : Forces 13 101 16 [2,1,0,8,12,11,7,6,0,10,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443163 : Forces 13 101 16 [2,1,15,8,12,11,7,6,0,10,4,5] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step443164 : Forces 13 101 16 [2,1,0,8,12,11,7,6,15,10,4,5] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step428930 : Forces 13 101 15 [2,1,0,8,12,11,7,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step443162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395615 : Forces 13 101 14 [2,1,0,8,12,11,7,6,0,10,4,5] [] Required := by
  refine advance 9 11 ?_ step428930
  decide +kernel

theorem step332107 : Forces 13 101 13 [2,1,0,8,12,11,7,6,0,10,4,5] [] Required := by
  refine advance 6 8 ?_ step395615
  decide +kernel

theorem step332108 : Forces 13 101 13 [2,1,0,8,0,11,7,6,12,10,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step236524 : Forces 13 101 12 [2,1,0,8,0,11,7,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step332105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332106⟩, True.intro⟩, step332107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236525 : Forces 13 101 12 [2,1,0,8,0,0,7,6,11,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step154697 : Forces 13 101 11 [2,1,0,8,0,0,7,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step236521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236522⟩, True.intro⟩, step236523⟩, step236524⟩, True.intro⟩, True.intro⟩, step236525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91234 : Forces 13 101 10 [2,1,0,8,0,0,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step154692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154693⟩, True.intro⟩, step154694⟩, step154695⟩, True.intro⟩, True.intro⟩, step154696⟩, step154697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44194 : Forces 13 101 9 [2,1,0,8,0,0,7,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91234
  decide +kernel

theorem step154698 : Forces 13 101 11 [2,1,0,0,8,0,7,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step154699 : Forces 13 101 11 [2,1,10,0,8,0,7,6,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step236526 : Forces 13 101 12 [2,1,0,10,8,0,7,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step236527 : Forces 13 101 12 [2,1,11,10,8,0,7,6,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step236528 : Forces 13 101 12 [2,1,0,10,8,11,7,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step236529 : Forces 13 101 12 [2,1,0,10,8,0,7,6,11,0,4,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step332109 : Forces 13 101 13 [2,1,0,10,8,0,7,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step332110 : Forces 13 101 13 [2,1,12,10,8,0,7,6,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step332111 : Forces 13 101 13 [2,1,0,10,8,12,7,6,0,11,4,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step332112 : Forces 13 101 13 [2,1,0,10,8,0,7,6,12,11,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step236530 : Forces 13 101 12 [2,1,0,10,8,0,7,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step332109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332110⟩, True.intro⟩, True.intro⟩, step332111⟩, True.intro⟩, True.intro⟩, step332112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154700 : Forces 13 101 11 [2,1,0,10,8,0,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step236526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236527⟩, True.intro⟩, True.intro⟩, step236528⟩, True.intro⟩, True.intro⟩, step236529⟩, step236530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236531 : Forces 13 101 12 [2,1,0,0,8,10,7,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step236532 : Forces 13 101 12 [2,1,11,0,8,10,7,6,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step332113 : Forces 13 101 13 [2,1,0,11,8,10,7,6,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step332114 : Forces 13 101 13 [2,1,12,11,8,10,7,6,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step332115 : Forces 13 101 13 [2,1,0,11,8,10,7,6,12,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step428931 : Forces 13 101 15 [2,1,0,11,8,10,7,6,0,12,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428932 : Forces 13 101 15 [2,1,14,11,8,10,7,6,0,12,4,5] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step428933 : Forces 13 101 15 [2,1,0,11,8,10,7,6,14,12,4,5] [] Required := by
  refine collision 3 7 7 11 36 ?_
  decide +kernel

theorem step395616 : Forces 13 101 14 [2,1,0,11,8,10,7,6,0,12,4,5] [] Required := by
  refine splitGap ?_ step428931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332116 : Forces 13 101 13 [2,1,0,11,8,10,7,6,0,12,4,5] [] Required := by
  refine advance 6 8 ?_ step395616
  decide +kernel

theorem step236533 : Forces 13 101 12 [2,1,0,11,8,10,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step332113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332115⟩, step332116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236534 : Forces 13 101 12 [2,1,0,0,8,10,7,6,11,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step332117 : Forces 13 101 13 [2,1,0,0,8,10,7,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step332118 : Forces 13 101 13 [2,1,12,0,8,10,7,6,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step332119 : Forces 13 101 13 [2,1,0,12,8,10,7,6,0,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step332120 : Forces 13 101 13 [2,1,0,0,8,10,7,6,12,11,4,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step236535 : Forces 13 101 12 [2,1,0,0,8,10,7,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step332117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332118⟩, step332119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154701 : Forces 13 101 11 [2,1,0,0,8,10,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step236531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236532⟩, step236533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236534⟩, step236535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154702 : Forces 13 101 11 [2,1,0,0,8,0,7,6,10,0,4,5] [] Required := by
  refine priced 10003 [(179,p 0x19314918a40c51c992629134618828c2),(714,p 0x19314918a40b51c992628f2c518828c2),(536,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step236536 : Forces 13 101 12 [2,1,0,0,8,0,7,6,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step236537 : Forces 13 101 12 [2,1,11,0,8,0,7,6,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step236538 : Forces 13 101 12 [2,1,0,11,8,0,7,6,0,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step236539 : Forces 13 101 12 [2,1,0,0,8,11,7,6,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step236540 : Forces 13 101 12 [2,1,0,0,8,0,7,6,11,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step154703 : Forces 13 101 11 [2,1,0,0,8,0,7,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step236536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236537⟩, step236538⟩, True.intro⟩, step236539⟩, True.intro⟩, True.intro⟩, step236540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91235 : Forces 13 101 10 [2,1,0,0,8,0,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step154698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154699⟩, step154700⟩, True.intro⟩, step154701⟩, True.intro⟩, True.intro⟩, step154702⟩, step154703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44195 : Forces 13 101 9 [2,1,0,0,8,0,7,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91235
  decide +kernel

theorem step154704 : Forces 13 101 11 [2,1,0,0,0,8,7,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step154705 : Forces 13 101 11 [2,1,10,0,0,8,7,6,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step236541 : Forces 13 101 12 [2,1,0,10,0,8,7,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step236542 : Forces 13 101 12 [2,1,11,10,0,8,7,6,0,0,4,5] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step236543 : Forces 13 101 12 [2,1,0,10,11,8,7,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step332121 : Forces 13 101 13 [2,1,0,10,0,8,7,6,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332122 : Forces 13 101 13 [2,1,12,10,0,8,7,6,11,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step332123 : Forces 13 101 13 [2,1,0,10,12,8,7,6,11,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332124 : Forces 13 101 13 [2,1,0,10,0,8,7,6,11,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step236544 : Forces 13 101 12 [2,1,0,10,0,8,7,6,11,0,4,5] [] Required := by
  refine splitGap ?_ step332121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332122⟩, True.intro⟩, step332123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236545 : Forces 13 101 12 [2,1,0,10,0,8,7,6,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154706 : Forces 13 101 11 [2,1,0,10,0,8,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step236541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236542⟩, True.intro⟩, step236543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236544⟩, step236545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236546 : Forces 13 101 12 [2,1,0,0,10,8,7,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step236547 : Forces 13 101 12 [2,1,11,0,10,8,7,6,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step236548 : Forces 13 101 12 [2,1,0,11,10,8,7,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step236549 : Forces 13 101 12 [2,1,0,0,10,8,7,6,11,0,4,5] [] Required := by
  refine priced 33 [(2,p 0x64c5246290314714a31134618830c2),(2,p 0x18a50b1c318818c2),(1,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step236550 : Forces 13 101 12 [2,1,0,0,10,8,7,6,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154707 : Forces 13 101 11 [2,1,0,0,10,8,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step236546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236547⟩, step236548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236549⟩, step236550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154708 : Forces 13 101 11 [2,1,0,0,0,8,7,6,10,0,4,5] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step236551 : Forces 13 101 12 [2,1,0,0,0,8,7,6,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step236552 : Forces 13 101 12 [2,1,11,0,0,8,7,6,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step332125 : Forces 13 101 13 [2,1,0,11,0,8,7,6,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332126 : Forces 13 101 13 [2,1,12,11,0,8,7,6,0,10,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step332127 : Forces 13 101 13 [2,1,0,11,12,8,7,6,0,10,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x264a501c318818c2),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step332128 : Forces 13 101 13 [2,1,0,11,0,8,7,6,12,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step236553 : Forces 13 101 12 [2,1,0,11,0,8,7,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step332125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332126⟩, True.intro⟩, step332127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236554 : Forces 13 101 12 [2,1,0,0,11,8,7,6,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step236555 : Forces 13 101 12 [2,1,0,0,0,8,7,6,11,10,4,5] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step154709 : Forces 13 101 11 [2,1,0,0,0,8,7,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step236551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236552⟩, step236553⟩, step236554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91236 : Forces 13 101 10 [2,1,0,0,0,8,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step154704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154705⟩, step154706⟩, step154707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154708⟩, step154709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44196 : Forces 13 101 9 [2,1,0,0,0,8,7,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91236
  decide +kernel

theorem step44197 : Forces 13 101 9 [2,1,0,0,0,0,7,6,8,0,4,5] [] Required := by
  refine priced 9999 [(500,p 0x326292314816a3934cf2c518828c2),(333,p 0x326292314816a39344f2c518828c2),(167,p 0xc96a4933cb24418820c2),(500,p 0xf2c91c318818c2),(333,p 0x2108)] ?_
  decide +kernel

theorem step44198 : Forces 13 101 9 [2,1,0,0,0,0,7,6,0,8,4,5] [] Required := by
  refine priced 10003 [(741,p 0x19312816939344f2c518828c2),(740,p 0x12948f2c91c318818c2),(371,p 0x12948d2c91c318818c2),(1481,p 0x6962108)] ?_
  decide +kernel

theorem step19685 : Forces 13 101 8 [2,1,0,0,0,0,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step44192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44193⟩, step44194⟩, step44195⟩, step44196⟩, True.intro⟩, True.intro⟩, step44197⟩, step44198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44199 : Forces 13 101 9 [2,1,0,0,0,0,0,6,7,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step44200 : Forces 13 101 9 [2,1,8,0,0,0,0,6,7,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44201 : Forces 13 101 9 [2,1,0,8,0,0,0,6,7,0,4,5] [] Required := by
  refine priced 10002 [(641,p 0x3262923148269a239482c518828c2),(128,p 0x32629231482699e31482c518828c2),(257,p 0x3262922d482699e31482c518828c2),(128,p 0x3262922d482699a314824418820c2),(769,p 0x1e318c)] ?_
  decide +kernel

theorem step44202 : Forces 13 101 9 [2,1,0,0,8,0,0,6,7,0,4,5] [] Required := by
  refine priced 10003 [(417,p 0x32629231482a992628f2c518828c2),(625,p 0x326292314826990628d2c518828c2),(208,p 0x294a2268c62891c318818c2),(417,p 0x318c)] ?_
  decide +kernel

theorem step154710 : Forces 13 101 11 [2,1,0,0,0,8,0,6,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step154711 : Forces 13 101 11 [2,1,10,0,0,8,0,6,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step236556 : Forces 13 101 12 [2,1,0,10,0,8,0,6,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236557 : Forces 13 101 12 [2,1,11,10,0,8,0,6,7,0,4,5] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step236558 : Forces 13 101 12 [2,1,0,10,11,8,0,6,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step332129 : Forces 13 101 13 [2,1,0,10,0,8,11,6,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332130 : Forces 13 101 13 [2,1,12,10,0,8,11,6,7,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step332131 : Forces 13 101 13 [2,1,0,10,12,8,11,6,7,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332132 : Forces 13 101 13 [2,1,0,10,0,8,11,6,7,12,4,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step236559 : Forces 13 101 12 [2,1,0,10,0,8,11,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step332129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332130⟩, True.intro⟩, step332131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236560 : Forces 13 101 12 [2,1,0,10,0,8,0,6,7,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154712 : Forces 13 101 11 [2,1,0,10,0,8,0,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step236556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236557⟩, True.intro⟩, step236558⟩, True.intro⟩, step236559⟩, True.intro⟩, True.intro⟩, step236560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154713 : Forces 13 101 11 [2,1,0,0,10,8,0,6,7,0,4,5] [] Required := by
  refine priced 10003 [(171,p 0x19314918a41524e612728f34618830c2),(513,p 0x19314918a41524e612728d2c518828c2),(342,p 0x19314918a41324e610728d2c518828c2),(85,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step236561 : Forces 13 101 12 [2,1,0,0,0,8,10,6,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step236562 : Forces 13 101 12 [2,1,11,0,0,8,10,6,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x32629231481e68a41842082102),(2,p 0x162108)] ?_
  decide +kernel

theorem step332133 : Forces 13 101 13 [2,1,0,11,0,8,10,6,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332134 : Forces 13 101 13 [2,1,12,11,0,8,10,6,7,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step332135 : Forces 13 101 13 [2,1,0,11,12,8,10,6,7,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step332136 : Forces 13 101 13 [2,1,0,11,0,8,10,6,7,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step236563 : Forces 13 101 12 [2,1,0,11,0,8,10,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step332133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332134⟩, True.intro⟩, step332135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236564 : Forces 13 101 12 [2,1,0,0,11,8,10,6,7,0,4,5] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step236565 : Forces 13 101 12 [2,1,0,0,0,8,10,6,7,11,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step154714 : Forces 13 101 11 [2,1,0,0,0,8,10,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step236561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236562⟩, step236563⟩, step236564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154715 : Forces 13 101 11 [2,1,0,0,0,8,0,6,7,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step91237 : Forces 13 101 10 [2,1,0,0,0,8,0,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step154710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154711⟩, step154712⟩, step154713⟩, True.intro⟩, step154714⟩, True.intro⟩, True.intro⟩, step154715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44203 : Forces 13 101 9 [2,1,0,0,0,8,0,6,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91237
  decide +kernel

theorem step44204 : Forces 13 101 9 [2,1,0,0,0,0,8,6,7,0,4,5] [] Required := by
  refine priced 9999 [(500,p 0x326292314816a3934cf2c518828c2),(333,p 0x326292314816a39344f2c518828c2),(167,p 0xc96a4933cb24418820c2),(500,p 0xf2c91c318818c2),(333,p 0x2108)] ?_
  decide +kernel

theorem step44205 : Forces 13 101 9 [2,1,0,0,0,0,0,6,7,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step19686 : Forces 13 101 8 [2,1,0,0,0,0,0,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step44199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44200⟩, step44201⟩, step44202⟩, step44203⟩, step44204⟩, True.intro⟩, True.intro⟩, step44205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44206 : Forces 13 101 9 [2,1,0,0,0,0,0,6,0,7,4,5] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step44207 : Forces 13 101 9 [2,1,8,0,0,0,0,6,0,7,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step154716 : Forces 13 101 11 [2,1,0,8,0,0,0,6,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step154717 : Forces 13 101 11 [2,1,10,8,0,0,0,6,0,7,4,5] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step154718 : Forces 13 101 11 [2,1,0,8,10,0,0,6,0,7,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step154719 : Forces 13 101 11 [2,1,0,8,0,10,0,6,0,7,4,5] [] Required := by
  refine priced 10003 [(556,p 0xc96941320e61e314824418820c2),(1111,p 0xb94941120e61a314824418820c2),(2222,p 0x739c294a)] ?_
  decide +kernel

theorem step154720 : Forces 13 101 11 [2,1,0,8,0,0,10,6,0,7,4,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step154721 : Forces 13 101 11 [2,1,0,8,0,0,0,6,10,7,4,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step91238 : Forces 13 101 10 [2,1,0,8,0,0,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step154716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154717⟩, True.intro⟩, step154718⟩, step154719⟩, step154720⟩, True.intro⟩, step154721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44208 : Forces 13 101 9 [2,1,0,8,0,0,0,6,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step91238
  decide +kernel

theorem step154722 : Forces 13 101 11 [2,1,0,0,8,0,0,6,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step154723 : Forces 13 101 11 [2,1,10,0,8,0,0,6,0,7,4,5] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step154724 : Forces 13 101 11 [2,1,0,10,8,0,0,6,0,7,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98941344831431882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step332137 : Forces 13 101 13 [2,1,0,0,8,10,0,6,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step332138 : Forces 13 101 13 [2,1,12,0,8,10,0,6,0,7,4,5] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0990730839468c41852082902),(1667,p 0x12948739c2108),(833,p 0x94a439ce),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step395617 : Forces 13 101 14 [2,1,0,12,8,10,0,6,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step395618 : Forces 13 101 14 [2,1,13,12,8,10,0,6,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step428934 : Forces 13 101 15 [2,1,0,12,8,10,13,6,0,7,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428935 : Forces 13 101 15 [2,1,14,12,8,10,13,6,0,7,4,5] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step428936 : Forces 13 101 15 [2,1,0,12,8,10,13,6,14,7,4,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step395619 : Forces 13 101 14 [2,1,0,12,8,10,13,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step428934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395620 : Forces 13 101 14 [2,1,0,12,8,10,0,6,13,7,4,5] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step332139 : Forces 13 101 13 [2,1,0,12,8,10,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step395617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395619⟩, True.intro⟩, step395620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332140 : Forces 13 101 13 [2,1,0,0,8,10,12,6,0,7,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step332141 : Forces 13 101 13 [2,1,0,0,8,10,0,6,12,7,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step236566 : Forces 13 101 12 [2,1,0,0,8,10,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step332137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332138⟩, step332139⟩, True.intro⟩, True.intro⟩, step332140⟩, True.intro⟩, step332141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154725 : Forces 13 101 11 [2,1,0,0,8,10,0,6,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step236566
  decide +kernel

theorem step154726 : Forces 13 101 11 [2,1,0,0,8,0,10,6,0,7,4,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step154727 : Forces 13 101 11 [2,1,0,0,8,0,0,6,10,7,4,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step91239 : Forces 13 101 10 [2,1,0,0,8,0,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step154722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154723⟩, step154724⟩, True.intro⟩, step154725⟩, step154726⟩, True.intro⟩, step154727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44209 : Forces 13 101 9 [2,1,0,0,8,0,0,6,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step91239
  decide +kernel

theorem step154728 : Forces 13 101 11 [2,1,0,0,0,8,0,6,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step154729 : Forces 13 101 11 [2,1,10,0,0,8,0,6,0,7,4,5] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step332142 : Forces 13 101 13 [2,1,0,10,0,8,0,6,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step332143 : Forces 13 101 13 [2,1,12,10,0,8,0,6,0,7,4,5] [] Required := by
  refine priced 16 [(1,p 0x1931282241cc3462902946),(4,p 0x264a50447398314a),(3,p 0x294a)] ?_
  decide +kernel

theorem step395621 : Forces 13 101 14 [2,1,0,10,12,8,0,6,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step395622 : Forces 13 101 14 [2,1,13,10,12,8,0,6,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step428937 : Forces 13 101 15 [2,1,0,10,12,8,13,6,0,7,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428938 : Forces 13 101 15 [2,1,14,10,12,8,13,6,0,7,4,5] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step428939 : Forces 13 101 15 [2,1,0,10,12,8,13,6,14,7,4,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step395623 : Forces 13 101 14 [2,1,0,10,12,8,13,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step428937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395624 : Forces 13 101 14 [2,1,0,10,12,8,0,6,13,7,4,5] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step332144 : Forces 13 101 13 [2,1,0,10,12,8,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step395621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395623⟩, True.intro⟩, step395624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395625 : Forces 13 101 14 [2,1,0,10,0,8,12,6,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step395626 : Forces 13 101 14 [2,1,13,10,0,8,12,6,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step428940 : Forces 13 101 15 [2,1,0,10,13,8,12,6,0,7,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428941 : Forces 13 101 15 [2,1,14,10,13,8,12,6,0,7,4,5] [] Required := by
  refine priced 3 [(1,p 0x2a4a50)] ?_
  decide +kernel

theorem step428942 : Forces 13 101 15 [2,1,0,10,13,8,12,6,14,7,4,5] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step395627 : Forces 13 101 14 [2,1,0,10,13,8,12,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step428940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395628 : Forces 13 101 14 [2,1,0,10,0,8,12,6,13,7,4,5] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step332145 : Forces 13 101 13 [2,1,0,10,0,8,12,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step395625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395626⟩, True.intro⟩, step395627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332146 : Forces 13 101 13 [2,1,0,10,0,8,0,6,12,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236567 : Forces 13 101 12 [2,1,0,10,0,8,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step332142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332143⟩, True.intro⟩, step332144⟩, True.intro⟩, step332145⟩, True.intro⟩, step332146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154730 : Forces 13 101 11 [2,1,0,10,0,8,0,6,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step236567
  decide +kernel

theorem step332147 : Forces 13 101 13 [2,1,0,0,10,8,0,6,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step332148 : Forces 13 101 13 [2,1,12,0,10,8,0,6,0,7,4,5] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0990730839468c41852082902),(1667,p 0x12948739c2108),(833,p 0x94a439ce),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step395629 : Forces 13 101 14 [2,1,0,12,10,8,0,6,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step395630 : Forces 13 101 14 [2,1,13,12,10,8,0,6,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step428943 : Forces 13 101 15 [2,1,0,12,10,8,13,6,0,7,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428944 : Forces 13 101 15 [2,1,14,12,10,8,13,6,0,7,4,5] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step428945 : Forces 13 101 15 [2,1,0,12,10,8,13,6,14,7,4,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step395631 : Forces 13 101 14 [2,1,0,12,10,8,13,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step428943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395632 : Forces 13 101 14 [2,1,0,12,10,8,0,6,13,7,4,5] [] Required := by
  refine collision 3 6 7 11 30 ?_
  decide +kernel

theorem step332149 : Forces 13 101 13 [2,1,0,12,10,8,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step395629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395631⟩, True.intro⟩, step395632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332150 : Forces 13 101 13 [2,1,0,0,10,8,12,6,0,7,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step332151 : Forces 13 101 13 [2,1,0,0,10,8,0,6,12,7,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step236568 : Forces 13 101 12 [2,1,0,0,10,8,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step332147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332148⟩, step332149⟩, True.intro⟩, True.intro⟩, step332150⟩, True.intro⟩, step332151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154731 : Forces 13 101 11 [2,1,0,0,10,8,0,6,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step236568
  decide +kernel

theorem step154732 : Forces 13 101 11 [2,1,0,0,0,8,10,6,0,7,4,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step154733 : Forces 13 101 11 [2,1,0,0,0,8,0,6,10,7,4,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step91240 : Forces 13 101 10 [2,1,0,0,0,8,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step154728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154729⟩, step154730⟩, step154731⟩, True.intro⟩, step154732⟩, True.intro⟩, step154733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44210 : Forces 13 101 9 [2,1,0,0,0,8,0,6,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step91240
  decide +kernel

theorem step44211 : Forces 13 101 9 [2,1,0,0,0,0,8,6,0,7,4,5] [] Required := by
  refine priced 10003 [(741,p 0x19312816939344f2c518828c2),(740,p 0x12948f2c91c318818c2),(371,p 0x12948d2c91c318818c2),(1481,p 0x6962108)] ?_
  decide +kernel

theorem step44212 : Forces 13 101 9 [2,1,0,0,0,0,0,6,8,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step19687 : Forces 13 101 8 [2,1,0,0,0,0,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step44206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44207⟩, step44208⟩, step44209⟩, step44210⟩, step44211⟩, True.intro⟩, step44212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19688 : Forces 13 101 8 [2,1,0,0,0,0,0,0,6,0,4,5] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step19689 : Forces 13 101 8 [2,1,7,0,0,0,0,0,6,0,4,5] [] Required := by
  refine priced 10002 [(476,p 0x64c524ca689e68a41852082902),(953,p 0x64c5249a689e68841842082102),(1428,p 0x2279a294a)] ?_
  decide +kernel

end Pure13L101
