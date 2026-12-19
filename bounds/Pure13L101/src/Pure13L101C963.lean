import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33368 : Forces 13 101 9 [1,3,0,6,7,0,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831439882c518828c2),(1,p 0xc98b5194d3447314318824418820c2),(1,p 0x64c5a89a689e318a1c318818c2)] ?_
  decide +kernel

theorem step33369 : Forces 13 101 9 [1,3,8,6,7,0,0,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534c83143988),(1,p 0xc98b5194d34473143188),(1,p 0x64c5a89a689e318a)] ?_
  decide +kernel

theorem step71651 : Forces 13 101 10 [1,3,0,6,7,8,0,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step71652 : Forces 13 101 10 [1,3,9,6,7,8,0,0,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step129961 : Forces 13 101 11 [1,3,0,6,7,8,9,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step129962 : Forces 13 101 11 [1,3,10,6,7,8,9,0,0,5,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step205098 : Forces 13 101 12 [1,3,0,6,7,8,9,10,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205099 : Forces 13 101 12 [1,3,11,6,7,8,9,10,0,5,0,2] [] Required := by
  refine collision 1 5 5 8 27 ?_
  decide +kernel

theorem step205100 : Forces 13 101 12 [1,3,0,6,7,8,9,10,11,5,0,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step205101 : Forces 13 101 12 [1,3,0,6,7,8,9,10,0,5,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step129963 : Forces 13 101 11 [1,3,0,6,7,8,9,10,0,5,0,2] [] Required := by
  refine splitGap ?_ step205098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205100⟩, True.intro⟩, step205101⟩, True.intro⟩
  decide +kernel

theorem step129964 : Forces 13 101 11 [1,3,0,6,7,8,9,0,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step129965 : Forces 13 101 11 [1,3,0,6,7,8,9,0,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step71653 : Forces 13 101 10 [1,3,0,6,7,8,9,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step129961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129963⟩, step129964⟩, True.intro⟩, step129965⟩, True.intro⟩
  decide +kernel

theorem step129966 : Forces 13 101 11 [1,3,0,6,7,8,0,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step129967 : Forces 13 101 11 [1,3,10,6,7,8,0,9,0,5,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step205102 : Forces 13 101 12 [1,3,0,6,7,8,10,9,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205103 : Forces 13 101 12 [1,3,11,6,7,8,10,9,0,5,0,2] [] Required := by
  refine collision 1 5 5 8 27 ?_
  decide +kernel

theorem step205104 : Forces 13 101 12 [1,3,0,6,7,8,10,9,11,5,0,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step205105 : Forces 13 101 12 [1,3,0,6,7,8,10,9,0,5,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step129968 : Forces 13 101 11 [1,3,0,6,7,8,10,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step205102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205104⟩, True.intro⟩, step205105⟩, True.intro⟩
  decide +kernel

theorem step129969 : Forces 13 101 11 [1,3,0,6,7,8,0,9,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step129970 : Forces 13 101 11 [1,3,0,6,7,8,0,9,0,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step71654 : Forces 13 101 10 [1,3,0,6,7,8,0,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step129966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129968⟩, True.intro⟩, step129969⟩, True.intro⟩, step129970⟩, True.intro⟩
  decide +kernel

theorem step129971 : Forces 13 101 11 [1,3,0,6,7,8,0,0,9,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step129972 : Forces 13 101 11 [1,3,10,6,7,8,0,0,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step205106 : Forces 13 101 12 [1,3,0,6,7,8,10,0,9,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205107 : Forces 13 101 12 [1,3,11,6,7,8,10,0,9,5,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step205108 : Forces 13 101 12 [1,3,0,6,7,8,10,11,9,5,0,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step205109 : Forces 13 101 12 [1,3,0,6,7,8,10,0,9,5,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step129973 : Forces 13 101 11 [1,3,0,6,7,8,10,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step205106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205108⟩, True.intro⟩, True.intro⟩, step205109⟩, True.intro⟩
  decide +kernel

theorem step129974 : Forces 13 101 11 [1,3,0,6,7,8,0,10,9,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b48c5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step129975 : Forces 13 101 11 [1,3,0,6,7,8,0,0,9,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step71655 : Forces 13 101 10 [1,3,0,6,7,8,0,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step129971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129973⟩, step129974⟩, True.intro⟩, True.intro⟩, step129975⟩, True.intro⟩
  decide +kernel

theorem step129976 : Forces 13 101 11 [1,3,0,6,7,8,0,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step129977 : Forces 13 101 11 [1,3,10,6,7,8,0,0,0,5,9,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step296261 : Forces 13 101 13 [1,3,0,6,7,8,10,0,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step296262 : Forces 13 101 13 [1,3,12,6,7,8,10,0,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step449715 : Forces 13 101 18 [1,3,0,6,7,8,10,12,0,5,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449716 : Forces 13 101 18 [1,3,17,6,7,8,10,12,0,5,9,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step449717 : Forces 13 101 18 [1,3,0,6,7,8,10,12,17,5,9,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step446158 : Forces 13 101 17 [1,3,0,6,7,8,10,12,0,5,9,2] [] Required := by
  refine splitGap ?_ step449715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437276 : Forces 13 101 16 [1,3,0,6,7,8,10,12,0,5,9,2] [] Required := by
  refine advance 9 12 ?_ step446158
  decide +kernel

theorem step416341 : Forces 13 101 15 [1,3,0,6,7,8,10,12,0,5,9,2] [] Required := by
  refine advance 4 6 ?_ step437276
  decide +kernel

theorem step373549 : Forces 13 101 14 [1,3,0,6,7,8,10,12,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416341
  decide +kernel

theorem step296263 : Forces 13 101 13 [1,3,0,6,7,8,10,12,0,5,9,2] [] Required := by
  refine advance 3 5 ?_ step373549
  decide +kernel

theorem step296264 : Forces 13 101 13 [1,3,0,6,7,8,10,0,12,5,9,2] [] Required := by
  refine priced 10003 [(1429,p 0x54841c420c2c418820c2),(2857,p 0x4210)] ?_
  decide +kernel

theorem step205110 : Forces 13 101 12 [1,3,0,6,7,8,10,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step296261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296263⟩, step296264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129978 : Forces 13 101 11 [1,3,0,6,7,8,10,0,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205110
  decide +kernel

theorem step296265 : Forces 13 101 13 [1,3,0,6,7,8,0,10,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296266 : Forces 13 101 13 [1,3,12,6,7,8,0,10,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step449718 : Forces 13 101 18 [1,3,0,6,7,8,12,10,0,5,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449719 : Forces 13 101 18 [1,3,17,6,7,8,12,10,0,5,9,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step449720 : Forces 13 101 18 [1,3,0,6,7,8,12,10,17,5,9,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step446159 : Forces 13 101 17 [1,3,0,6,7,8,12,10,0,5,9,2] [] Required := by
  refine splitGap ?_ step449718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437277 : Forces 13 101 16 [1,3,0,6,7,8,12,10,0,5,9,2] [] Required := by
  refine advance 9 12 ?_ step446159
  decide +kernel

theorem step416342 : Forces 13 101 15 [1,3,0,6,7,8,12,10,0,5,9,2] [] Required := by
  refine advance 4 6 ?_ step437277
  decide +kernel

theorem step373550 : Forces 13 101 14 [1,3,0,6,7,8,12,10,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416342
  decide +kernel

theorem step296267 : Forces 13 101 13 [1,3,0,6,7,8,12,10,0,5,9,2] [] Required := by
  refine advance 3 5 ?_ step373550
  decide +kernel

theorem step296268 : Forces 13 101 13 [1,3,0,6,7,8,0,10,12,5,9,2] [] Required := by
  refine priced 10003 [(1429,p 0x44739839ca2c418820c2),(4285,p 0x39ce)] ?_
  decide +kernel

theorem step205111 : Forces 13 101 12 [1,3,0,6,7,8,0,10,0,5,9,2] [] Required := by
  refine splitGap ?_ step296265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296267⟩, True.intro⟩, step296268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129979 : Forces 13 101 11 [1,3,0,6,7,8,0,10,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205111
  decide +kernel

theorem step129980 : Forces 13 101 11 [1,3,0,6,7,8,0,0,10,5,9,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step71656 : Forces 13 101 10 [1,3,0,6,7,8,0,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step129976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129978⟩, step129979⟩, step129980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33370 : Forces 13 101 9 [1,3,0,6,7,8,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71653⟩, step71654⟩, step71655⟩, True.intro⟩, step71656⟩, True.intro⟩
  decide +kernel

theorem step71657 : Forces 13 101 10 [1,3,0,6,7,0,8,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step71658 : Forces 13 101 10 [1,3,9,6,7,0,8,0,0,5,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step129981 : Forces 13 101 11 [1,3,0,6,7,9,8,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step129982 : Forces 13 101 11 [1,3,10,6,7,9,8,0,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step205112 : Forces 13 101 12 [1,3,0,6,7,9,8,10,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205113 : Forces 13 101 12 [1,3,11,6,7,9,8,10,0,5,0,2] [] Required := by
  refine collision 1 5 5 8 27 ?_
  decide +kernel

theorem step205114 : Forces 13 101 12 [1,3,0,6,7,9,8,10,11,5,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step205115 : Forces 13 101 12 [1,3,0,6,7,9,8,10,0,5,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step129983 : Forces 13 101 11 [1,3,0,6,7,9,8,10,0,5,0,2] [] Required := by
  refine splitGap ?_ step205112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205114⟩, True.intro⟩, step205115⟩, True.intro⟩
  decide +kernel

theorem step205116 : Forces 13 101 12 [1,3,0,6,7,9,8,0,10,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205117 : Forces 13 101 12 [1,3,11,6,7,9,8,0,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step205118 : Forces 13 101 12 [1,3,0,6,7,9,8,11,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step205119 : Forces 13 101 12 [1,3,0,6,7,9,8,0,10,5,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step129984 : Forces 13 101 11 [1,3,0,6,7,9,8,0,10,5,0,2] [] Required := by
  refine splitGap ?_ step205116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205118⟩, True.intro⟩, True.intro⟩, step205119⟩, True.intro⟩
  decide +kernel

theorem step129985 : Forces 13 101 11 [1,3,0,6,7,9,8,0,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step71659 : Forces 13 101 10 [1,3,0,6,7,9,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step129981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129983⟩, step129984⟩, True.intro⟩, step129985⟩, True.intro⟩
  decide +kernel

theorem step129986 : Forces 13 101 11 [1,3,0,6,7,0,8,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step129987 : Forces 13 101 11 [1,3,10,6,7,0,8,9,0,5,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step129988 : Forces 13 101 11 [1,3,0,6,7,10,8,9,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step129989 : Forces 13 101 11 [1,3,0,6,7,0,8,9,10,5,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step129990 : Forces 13 101 11 [1,3,0,6,7,0,8,9,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step71660 : Forces 13 101 10 [1,3,0,6,7,0,8,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step129986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129987⟩, True.intro⟩, True.intro⟩, step129988⟩, True.intro⟩, True.intro⟩, step129989⟩, True.intro⟩, step129990⟩, True.intro⟩
  decide +kernel

theorem step129991 : Forces 13 101 11 [1,3,0,6,7,0,8,0,9,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129992 : Forces 13 101 11 [1,3,10,6,7,0,8,0,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step205120 : Forces 13 101 12 [1,3,0,6,7,10,8,0,9,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205121 : Forces 13 101 12 [1,3,11,6,7,10,8,0,9,5,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step205122 : Forces 13 101 12 [1,3,0,6,7,10,8,11,9,5,0,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step205123 : Forces 13 101 12 [1,3,0,6,7,10,8,0,9,5,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step129993 : Forces 13 101 11 [1,3,0,6,7,10,8,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step205120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205122⟩, True.intro⟩, True.intro⟩, step205123⟩, True.intro⟩
  decide +kernel

theorem step129994 : Forces 13 101 11 [1,3,0,6,7,0,8,10,9,5,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step205124 : Forces 13 101 12 [1,3,0,6,7,0,8,0,9,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step205125 : Forces 13 101 12 [1,3,11,6,7,0,8,0,9,5,10,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step205126 : Forces 13 101 12 [1,3,0,6,7,11,8,0,9,5,10,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step205127 : Forces 13 101 12 [1,3,0,6,7,0,8,11,9,5,10,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step129995 : Forces 13 101 11 [1,3,0,6,7,0,8,0,9,5,10,2] [] Required := by
  refine splitGap ?_ step205124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205125⟩, True.intro⟩, True.intro⟩, step205126⟩, True.intro⟩, step205127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71661 : Forces 13 101 10 [1,3,0,6,7,0,8,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step129991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129992⟩, True.intro⟩, True.intro⟩, step129993⟩, True.intro⟩, step129994⟩, True.intro⟩, True.intro⟩, step129995⟩, True.intro⟩
  decide +kernel

theorem step129996 : Forces 13 101 11 [1,3,0,6,7,0,8,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129997 : Forces 13 101 11 [1,3,10,6,7,0,8,0,0,5,9,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step296269 : Forces 13 101 13 [1,3,0,6,7,10,8,0,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step296270 : Forces 13 101 13 [1,3,12,6,7,10,8,0,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step437278 : Forces 13 101 16 [1,3,0,6,7,10,8,12,0,5,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437279 : Forces 13 101 16 [1,3,15,6,7,10,8,12,0,5,9,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step437280 : Forces 13 101 16 [1,3,0,6,7,10,8,12,15,5,9,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step416343 : Forces 13 101 15 [1,3,0,6,7,10,8,12,0,5,9,2] [] Required := by
  refine splitGap ?_ step437278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373551 : Forces 13 101 14 [1,3,0,6,7,10,8,12,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416343
  decide +kernel

theorem step296271 : Forces 13 101 13 [1,3,0,6,7,10,8,12,0,5,9,2] [] Required := by
  refine advance 3 5 ?_ step373551
  decide +kernel

theorem step296272 : Forces 13 101 13 [1,3,0,6,7,10,8,0,12,5,9,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step205128 : Forces 13 101 12 [1,3,0,6,7,10,8,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step296269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296271⟩, step296272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129998 : Forces 13 101 11 [1,3,0,6,7,10,8,0,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205128
  decide +kernel

theorem step296273 : Forces 13 101 13 [1,3,0,6,7,0,8,10,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step296274 : Forces 13 101 13 [1,3,12,6,7,0,8,10,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step437281 : Forces 13 101 16 [1,3,0,6,7,12,8,10,0,5,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437282 : Forces 13 101 16 [1,3,15,6,7,12,8,10,0,5,9,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step437283 : Forces 13 101 16 [1,3,0,6,7,12,8,10,15,5,9,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step416344 : Forces 13 101 15 [1,3,0,6,7,12,8,10,0,5,9,2] [] Required := by
  refine splitGap ?_ step437281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373552 : Forces 13 101 14 [1,3,0,6,7,12,8,10,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416344
  decide +kernel

theorem step296275 : Forces 13 101 13 [1,3,0,6,7,12,8,10,0,5,9,2] [] Required := by
  refine advance 3 5 ?_ step373552
  decide +kernel

theorem step296276 : Forces 13 101 13 [1,3,0,6,7,0,8,10,12,5,9,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step205129 : Forces 13 101 12 [1,3,0,6,7,0,8,10,0,5,9,2] [] Required := by
  refine splitGap ?_ step296273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296274⟩, True.intro⟩, True.intro⟩, step296275⟩, True.intro⟩, True.intro⟩, step296276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129999 : Forces 13 101 11 [1,3,0,6,7,0,8,10,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205129
  decide +kernel

theorem step296277 : Forces 13 101 13 [1,3,0,6,7,0,8,0,10,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step296278 : Forces 13 101 13 [1,3,12,6,7,0,8,0,10,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step449721 : Forces 13 101 18 [1,3,0,6,7,12,8,0,10,5,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step449722 : Forces 13 101 18 [1,3,17,6,7,12,8,0,10,5,9,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step449723 : Forces 13 101 18 [1,3,0,6,7,12,8,17,10,5,9,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step446160 : Forces 13 101 17 [1,3,0,6,7,12,8,0,10,5,9,2] [] Required := by
  refine splitGap ?_ step449721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437284 : Forces 13 101 16 [1,3,0,6,7,12,8,0,10,5,9,2] [] Required := by
  refine advance 9 12 ?_ step446160
  decide +kernel

theorem step416345 : Forces 13 101 15 [1,3,0,6,7,12,8,0,10,5,9,2] [] Required := by
  refine advance 8 10 ?_ step437284
  decide +kernel

theorem step373553 : Forces 13 101 14 [1,3,0,6,7,12,8,0,10,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416345
  decide +kernel

theorem step296279 : Forces 13 101 13 [1,3,0,6,7,12,8,0,10,5,9,2] [] Required := by
  refine advance 3 5 ?_ step373553
  decide +kernel

theorem step296280 : Forces 13 101 13 [1,3,0,6,7,0,8,12,10,5,9,2] [] Required := by
  refine priced 9 [(1,p 0x4c731439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step205130 : Forces 13 101 12 [1,3,0,6,7,0,8,0,10,5,9,2] [] Required := by
  refine splitGap ?_ step296277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296278⟩, True.intro⟩, True.intro⟩, step296279⟩, True.intro⟩, step296280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130000 : Forces 13 101 11 [1,3,0,6,7,0,8,0,10,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205130
  decide +kernel

theorem step71662 : Forces 13 101 10 [1,3,0,6,7,0,8,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step129996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129997⟩, True.intro⟩, True.intro⟩, step129998⟩, True.intro⟩, step129999⟩, step130000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33371 : Forces 13 101 9 [1,3,0,6,7,0,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71658⟩, True.intro⟩, True.intro⟩, step71659⟩, True.intro⟩, step71660⟩, step71661⟩, True.intro⟩, step71662⟩, True.intro⟩
  decide +kernel

theorem step71663 : Forces 13 101 10 [1,3,0,6,7,0,0,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step71664 : Forces 13 101 10 [1,3,9,6,7,0,0,8,0,5,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step130001 : Forces 13 101 11 [1,3,0,6,7,9,0,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130002 : Forces 13 101 11 [1,3,10,6,7,9,0,8,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step205131 : Forces 13 101 12 [1,3,0,6,7,9,10,8,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205132 : Forces 13 101 12 [1,3,11,6,7,9,10,8,0,5,0,2] [] Required := by
  refine collision 1 5 5 8 27 ?_
  decide +kernel

theorem step205133 : Forces 13 101 12 [1,3,0,6,7,9,10,8,11,5,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step205134 : Forces 13 101 12 [1,3,0,6,7,9,10,8,0,5,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step130003 : Forces 13 101 11 [1,3,0,6,7,9,10,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step205131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205133⟩, True.intro⟩, step205134⟩, True.intro⟩
  decide +kernel

theorem step130004 : Forces 13 101 11 [1,3,0,6,7,9,0,8,10,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b48c5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step205135 : Forces 13 101 12 [1,3,0,6,7,9,0,8,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step205136 : Forces 13 101 12 [1,3,11,6,7,9,0,8,0,5,10,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step416346 : Forces 13 101 15 [1,3,0,6,7,9,11,8,0,5,10,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416347 : Forces 13 101 15 [1,3,14,6,7,9,11,8,0,5,10,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step416348 : Forces 13 101 15 [1,3,0,6,7,9,11,8,14,5,10,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step373554 : Forces 13 101 14 [1,3,0,6,7,9,11,8,0,5,10,2] [] Required := by
  refine splitGap ?_ step416346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296281 : Forces 13 101 13 [1,3,0,6,7,9,11,8,0,5,10,2] [] Required := by
  refine advance 3 5 ?_ step373554
  decide +kernel

theorem step205137 : Forces 13 101 12 [1,3,0,6,7,9,11,8,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step296281
  decide +kernel

theorem step205138 : Forces 13 101 12 [1,3,0,6,7,9,0,8,11,5,10,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step130005 : Forces 13 101 11 [1,3,0,6,7,9,0,8,0,5,10,2] [] Required := by
  refine splitGap ?_ step205135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205137⟩, True.intro⟩, step205138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71665 : Forces 13 101 10 [1,3,0,6,7,9,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130003⟩, True.intro⟩, step130004⟩, True.intro⟩, step130005⟩, True.intro⟩
  decide +kernel

theorem step130006 : Forces 13 101 11 [1,3,0,6,7,0,9,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step130007 : Forces 13 101 11 [1,3,10,6,7,0,9,8,0,5,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step130008 : Forces 13 101 11 [1,3,0,6,7,10,9,8,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step130009 : Forces 13 101 11 [1,3,0,6,7,0,9,8,10,5,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step130010 : Forces 13 101 11 [1,3,0,6,7,0,9,8,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step71666 : Forces 13 101 10 [1,3,0,6,7,0,9,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130007⟩, True.intro⟩, True.intro⟩, step130008⟩, True.intro⟩, True.intro⟩, step130009⟩, True.intro⟩, step130010⟩, True.intro⟩
  decide +kernel

theorem step71667 : Forces 13 101 10 [1,3,0,6,7,0,0,8,9,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b41544831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step130011 : Forces 13 101 11 [1,3,0,6,7,0,0,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step130012 : Forces 13 101 11 [1,3,10,6,7,0,0,8,0,5,9,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step296282 : Forces 13 101 13 [1,3,0,6,7,10,0,8,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296283 : Forces 13 101 13 [1,3,12,6,7,10,0,8,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step437285 : Forces 13 101 16 [1,3,0,6,7,10,12,8,0,5,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437286 : Forces 13 101 16 [1,3,15,6,7,10,12,8,0,5,9,2] [] Required := by
  refine priced 7 [(1,p 0x325a50)] ?_
  decide +kernel

theorem step437287 : Forces 13 101 16 [1,3,0,6,7,10,12,8,15,5,9,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step416349 : Forces 13 101 15 [1,3,0,6,7,10,12,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step437285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373555 : Forces 13 101 14 [1,3,0,6,7,10,12,8,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416349
  decide +kernel

theorem step296284 : Forces 13 101 13 [1,3,0,6,7,10,12,8,0,5,9,2] [] Required := by
  refine advance 3 5 ?_ step373555
  decide +kernel

theorem step296285 : Forces 13 101 13 [1,3,0,6,7,10,0,8,12,5,9,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step205139 : Forces 13 101 12 [1,3,0,6,7,10,0,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step296282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296284⟩, True.intro⟩, step296285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130013 : Forces 13 101 11 [1,3,0,6,7,10,0,8,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205139
  decide +kernel

theorem step296286 : Forces 13 101 13 [1,3,0,6,7,0,10,8,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step296287 : Forces 13 101 13 [1,3,12,6,7,0,10,8,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step437288 : Forces 13 101 16 [1,3,0,6,7,12,10,8,0,5,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437289 : Forces 13 101 16 [1,3,15,6,7,12,10,8,0,5,9,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step437290 : Forces 13 101 16 [1,3,0,6,7,12,10,8,15,5,9,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step416350 : Forces 13 101 15 [1,3,0,6,7,12,10,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step437288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373556 : Forces 13 101 14 [1,3,0,6,7,12,10,8,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416350
  decide +kernel

theorem step296288 : Forces 13 101 13 [1,3,0,6,7,12,10,8,0,5,9,2] [] Required := by
  refine advance 3 5 ?_ step373556
  decide +kernel

theorem step296289 : Forces 13 101 13 [1,3,0,6,7,0,10,8,12,5,9,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step205140 : Forces 13 101 12 [1,3,0,6,7,0,10,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step296286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296287⟩, True.intro⟩, True.intro⟩, step296288⟩, True.intro⟩, True.intro⟩, step296289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130014 : Forces 13 101 11 [1,3,0,6,7,0,10,8,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205140
  decide +kernel

theorem step130015 : Forces 13 101 11 [1,3,0,6,7,0,0,8,10,5,9,2] [] Required := by
  refine priced 9 [(1,p 0x1544831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step71668 : Forces 13 101 10 [1,3,0,6,7,0,0,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step130011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130012⟩, True.intro⟩, True.intro⟩, step130013⟩, step130014⟩, True.intro⟩, step130015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33372 : Forces 13 101 9 [1,3,0,6,7,0,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step71663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71664⟩, True.intro⟩, True.intro⟩, step71665⟩, step71666⟩, True.intro⟩, step71667⟩, True.intro⟩, step71668⟩, True.intro⟩
  decide +kernel

theorem step33373 : Forces 13 101 9 [1,3,0,6,7,0,0,0,8,5,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step33374 : Forces 13 101 9 [1,3,0,6,7,0,0,0,0,5,8,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step14709 : Forces 13 101 8 [1,3,0,6,7,0,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step33368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33369⟩, True.intro⟩, True.intro⟩, step33370⟩, step33371⟩, step33372⟩, step33373⟩, True.intro⟩, step33374⟩, True.intro⟩
  decide +kernel

end Pure13L101
