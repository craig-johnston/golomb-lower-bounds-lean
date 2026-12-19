import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step119489 : Forces 13 101 11 [1,6,9,0,4,8,0,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step119490 : Forces 13 101 11 [1,6,9,10,4,8,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step190131 : Forces 13 101 12 [1,6,9,0,4,8,10,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step190132 : Forces 13 101 12 [1,6,9,11,4,8,10,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step362336 : Forces 13 101 14 [1,6,9,0,4,8,10,11,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step362337 : Forces 13 101 14 [1,6,9,13,4,8,10,11,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step410771 : Forces 13 101 15 [1,6,9,0,4,8,10,11,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410772 : Forces 13 101 15 [1,6,9,14,4,8,10,11,13,0,2,3] [] Required := by
  refine collision 0 5 6 9 34 ?_
  decide +kernel

theorem step410773 : Forces 13 101 15 [1,6,9,0,4,8,10,11,13,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step362338 : Forces 13 101 14 [1,6,9,0,4,8,10,11,13,0,2,3] [] Required := by
  refine splitGap ?_ step410771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362339 : Forces 13 101 14 [1,6,9,0,4,8,10,11,0,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step277853 : Forces 13 101 13 [1,6,9,0,4,8,10,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step362336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362338⟩, step362339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190133 : Forces 13 101 12 [1,6,9,0,4,8,10,11,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277853
  decide +kernel

theorem step362340 : Forces 13 101 14 [1,6,9,0,4,8,10,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step362341 : Forces 13 101 14 [1,6,9,13,4,8,10,0,11,0,2,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step410774 : Forces 13 101 15 [1,6,9,0,4,8,10,13,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410775 : Forces 13 101 15 [1,6,9,14,4,8,10,13,11,0,2,3] [] Required := by
  refine collision 0 5 6 9 34 ?_
  decide +kernel

theorem step410776 : Forces 13 101 15 [1,6,9,0,4,8,10,13,11,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step362342 : Forces 13 101 14 [1,6,9,0,4,8,10,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step410774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362343 : Forces 13 101 14 [1,6,9,0,4,8,10,0,11,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step277854 : Forces 13 101 13 [1,6,9,0,4,8,10,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step362340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362342⟩, True.intro⟩, step362343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190134 : Forces 13 101 12 [1,6,9,0,4,8,10,0,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277854
  decide +kernel

theorem step190135 : Forces 13 101 12 [1,6,9,0,4,8,10,0,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step119491 : Forces 13 101 11 [1,6,9,0,4,8,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step190131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190133⟩, step190134⟩, step190135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190136 : Forces 13 101 12 [1,6,9,0,4,8,0,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step190137 : Forces 13 101 12 [1,6,9,11,4,8,0,10,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step362344 : Forces 13 101 14 [1,6,9,0,4,8,11,10,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step362345 : Forces 13 101 14 [1,6,9,13,4,8,11,10,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step362346 : Forces 13 101 14 [1,6,9,0,4,8,11,10,13,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step362347 : Forces 13 101 14 [1,6,9,0,4,8,11,10,0,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step277855 : Forces 13 101 13 [1,6,9,0,4,8,11,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step362344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362346⟩, step362347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190138 : Forces 13 101 12 [1,6,9,0,4,8,11,10,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277855
  decide +kernel

theorem step362348 : Forces 13 101 14 [1,6,9,0,4,8,0,10,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362349 : Forces 13 101 14 [1,6,9,13,4,8,0,10,11,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step362350 : Forces 13 101 14 [1,6,9,0,4,8,13,10,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step362351 : Forces 13 101 14 [1,6,9,0,4,8,0,10,11,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step277856 : Forces 13 101 13 [1,6,9,0,4,8,0,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step362348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362349⟩, True.intro⟩, True.intro⟩, step362350⟩, True.intro⟩, True.intro⟩, step362351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190139 : Forces 13 101 12 [1,6,9,0,4,8,0,10,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277856
  decide +kernel

theorem step190140 : Forces 13 101 12 [1,6,9,0,4,8,0,10,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step119492 : Forces 13 101 11 [1,6,9,0,4,8,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step190136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190137⟩, True.intro⟩, True.intro⟩, step190138⟩, True.intro⟩, step190139⟩, step190140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190141 : Forces 13 101 12 [1,6,9,0,4,8,0,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step190142 : Forces 13 101 12 [1,6,9,11,4,8,0,0,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step362352 : Forces 13 101 14 [1,6,9,0,4,8,11,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step362353 : Forces 13 101 14 [1,6,9,13,4,8,11,0,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step362354 : Forces 13 101 14 [1,6,9,0,4,8,11,13,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step362355 : Forces 13 101 14 [1,6,9,0,4,8,11,0,10,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step277857 : Forces 13 101 13 [1,6,9,0,4,8,11,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step362352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362354⟩, True.intro⟩, step362355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190143 : Forces 13 101 12 [1,6,9,0,4,8,11,0,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277857
  decide +kernel

theorem step362356 : Forces 13 101 14 [1,6,9,0,4,8,0,11,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362357 : Forces 13 101 14 [1,6,9,13,4,8,0,11,10,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step362358 : Forces 13 101 14 [1,6,9,0,4,8,13,11,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step362359 : Forces 13 101 14 [1,6,9,0,4,8,0,11,10,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step277858 : Forces 13 101 13 [1,6,9,0,4,8,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step362356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362357⟩, True.intro⟩, True.intro⟩, step362358⟩, True.intro⟩, True.intro⟩, step362359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190144 : Forces 13 101 12 [1,6,9,0,4,8,0,11,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277858
  decide +kernel

theorem step190145 : Forces 13 101 12 [1,6,9,0,4,8,0,0,10,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step119493 : Forces 13 101 11 [1,6,9,0,4,8,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step190141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190142⟩, True.intro⟩, True.intro⟩, step190143⟩, step190144⟩, True.intro⟩, step190145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119494 : Forces 13 101 11 [1,6,9,0,4,8,0,0,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step64931 : Forces 13 101 10 [1,6,9,0,4,8,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119490⟩, True.intro⟩, True.intro⟩, step119491⟩, step119492⟩, step119493⟩, step119494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119495 : Forces 13 101 11 [1,6,0,9,4,8,0,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step119496 : Forces 13 101 11 [1,6,10,9,4,8,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step190146 : Forces 13 101 12 [1,6,0,9,4,8,10,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step190147 : Forces 13 101 12 [1,6,11,9,4,8,10,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step190148 : Forces 13 101 12 [1,6,0,9,4,8,10,11,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step410777 : Forces 13 101 15 [1,6,0,9,4,8,10,0,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step410778 : Forces 13 101 15 [1,6,14,9,4,8,10,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step435227 : Forces 13 101 16 [1,6,0,9,4,8,10,14,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435228 : Forces 13 101 16 [1,6,15,9,4,8,10,14,11,0,2,3] [] Required := by
  refine collision 0 5 6 9 35 ?_
  decide +kernel

theorem step435229 : Forces 13 101 16 [1,6,0,9,4,8,10,14,11,15,2,3] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step410779 : Forces 13 101 15 [1,6,0,9,4,8,10,14,11,0,2,3] [] Required := by
  refine splitGap ?_ step435227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435230 : Forces 13 101 16 [1,6,0,9,4,8,10,0,11,14,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step435231 : Forces 13 101 16 [1,6,15,9,4,8,10,0,11,14,2,3] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step435232 : Forces 13 101 16 [1,6,0,9,4,8,10,15,11,14,2,3] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step410780 : Forces 13 101 15 [1,6,0,9,4,8,10,0,11,14,2,3] [] Required := by
  refine splitGap ?_ step435230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362360 : Forces 13 101 14 [1,6,0,9,4,8,10,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step410777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410779⟩, True.intro⟩, step410780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277859 : Forces 13 101 13 [1,6,0,9,4,8,10,0,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362360
  decide +kernel

theorem step190149 : Forces 13 101 12 [1,6,0,9,4,8,10,0,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277859
  decide +kernel

theorem step190150 : Forces 13 101 12 [1,6,0,9,4,8,10,0,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119497 : Forces 13 101 11 [1,6,0,9,4,8,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step190146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190148⟩, step190149⟩, step190150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190151 : Forces 13 101 12 [1,6,0,9,4,8,0,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step190152 : Forces 13 101 12 [1,6,11,9,4,8,0,10,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step190153 : Forces 13 101 12 [1,6,0,9,4,8,11,10,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step190154 : Forces 13 101 12 [1,6,0,9,4,8,0,10,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step190155 : Forces 13 101 12 [1,6,0,9,4,8,0,10,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119498 : Forces 13 101 11 [1,6,0,9,4,8,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step190151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190153⟩, True.intro⟩, step190154⟩, step190155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190156 : Forces 13 101 12 [1,6,0,9,4,8,0,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step190157 : Forces 13 101 12 [1,6,11,9,4,8,0,0,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step410781 : Forces 13 101 15 [1,6,0,9,4,8,11,0,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step410782 : Forces 13 101 15 [1,6,14,9,4,8,11,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step435233 : Forces 13 101 16 [1,6,0,9,4,8,11,14,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435234 : Forces 13 101 16 [1,6,15,9,4,8,11,14,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step435235 : Forces 13 101 16 [1,6,0,9,4,8,11,14,10,15,2,3] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step410783 : Forces 13 101 15 [1,6,0,9,4,8,11,14,10,0,2,3] [] Required := by
  refine splitGap ?_ step435233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410784 : Forces 13 101 15 [1,6,0,9,4,8,11,0,10,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step362361 : Forces 13 101 14 [1,6,0,9,4,8,11,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step410781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410783⟩, True.intro⟩, step410784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277860 : Forces 13 101 13 [1,6,0,9,4,8,11,0,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362361
  decide +kernel

theorem step190158 : Forces 13 101 12 [1,6,0,9,4,8,11,0,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277860
  decide +kernel

theorem step190159 : Forces 13 101 12 [1,6,0,9,4,8,0,11,10,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step190160 : Forces 13 101 12 [1,6,0,9,4,8,0,0,10,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119499 : Forces 13 101 11 [1,6,0,9,4,8,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step190156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190158⟩, step190159⟩, True.intro⟩, step190160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119500 : Forces 13 101 11 [1,6,0,9,4,8,0,0,0,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step64932 : Forces 13 101 10 [1,6,0,9,4,8,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119497⟩, step119498⟩, step119499⟩, step119500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119501 : Forces 13 101 11 [1,6,0,0,4,8,9,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step119502 : Forces 13 101 11 [1,6,10,0,4,8,9,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step190161 : Forces 13 101 12 [1,6,0,10,4,8,9,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step190162 : Forces 13 101 12 [1,6,11,10,4,8,9,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step362362 : Forces 13 101 14 [1,6,0,10,4,8,9,11,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step362363 : Forces 13 101 14 [1,6,13,10,4,8,9,11,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step435236 : Forces 13 101 16 [1,6,0,10,4,8,9,11,13,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435237 : Forces 13 101 16 [1,6,15,10,4,8,9,11,13,0,2,3] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step435238 : Forces 13 101 16 [1,6,0,10,4,8,9,11,13,15,2,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step410785 : Forces 13 101 15 [1,6,0,10,4,8,9,11,13,0,2,3] [] Required := by
  refine splitGap ?_ step435236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362364 : Forces 13 101 14 [1,6,0,10,4,8,9,11,13,0,2,3] [] Required := by
  refine advance 3 5 ?_ step410785
  decide +kernel

theorem step362365 : Forces 13 101 14 [1,6,0,10,4,8,9,11,0,13,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step277861 : Forces 13 101 13 [1,6,0,10,4,8,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step362362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362364⟩, step362365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190163 : Forces 13 101 12 [1,6,0,10,4,8,9,11,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277861
  decide +kernel

theorem step362366 : Forces 13 101 14 [1,6,0,10,4,8,9,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362367 : Forces 13 101 14 [1,6,13,10,4,8,9,0,11,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step362368 : Forces 13 101 14 [1,6,0,10,4,8,9,13,11,0,2,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step362369 : Forces 13 101 14 [1,6,0,10,4,8,9,0,11,13,2,3] [] Required := by
  refine priced 1 [(1,p 0x842018c6)] ?_
  decide +kernel

theorem step277862 : Forces 13 101 13 [1,6,0,10,4,8,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step362366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362368⟩, True.intro⟩, step362369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190164 : Forces 13 101 12 [1,6,0,10,4,8,9,0,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277862
  decide +kernel

theorem step190165 : Forces 13 101 12 [1,6,0,10,4,8,9,0,0,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x194c941c420c2c418820c2),(1,p 0x1344841c18c6),(1,p 0x264210)] ?_
  decide +kernel

theorem step119503 : Forces 13 101 11 [1,6,0,10,4,8,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step190161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190163⟩, step190164⟩, step190165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190166 : Forces 13 101 12 [1,6,0,0,4,8,9,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step190167 : Forces 13 101 12 [1,6,11,0,4,8,9,10,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step362370 : Forces 13 101 14 [1,6,0,11,4,8,9,10,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step362371 : Forces 13 101 14 [1,6,13,11,4,8,9,10,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step362372 : Forces 13 101 14 [1,6,0,11,4,8,9,10,13,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step362373 : Forces 13 101 14 [1,6,0,11,4,8,9,10,0,13,2,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step277863 : Forces 13 101 13 [1,6,0,11,4,8,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step362370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362372⟩, step362373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190168 : Forces 13 101 12 [1,6,0,11,4,8,9,10,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277863
  decide +kernel

theorem step190169 : Forces 13 101 12 [1,6,0,0,4,8,9,10,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step190170 : Forces 13 101 12 [1,6,0,0,4,8,9,10,0,11,2,3] [] Required := by
  refine priced 11 [(1,p 0xc92940d1c318818c2),(2,p 0x992940b1c318818c2),(2,p 0x25291618c6)] ?_
  decide +kernel

theorem step119504 : Forces 13 101 11 [1,6,0,0,4,8,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step190166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190167⟩, step190168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190169⟩, step190170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190171 : Forces 13 101 12 [1,6,0,0,4,8,9,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step190172 : Forces 13 101 12 [1,6,11,0,4,8,9,0,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step362374 : Forces 13 101 14 [1,6,0,11,4,8,9,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362375 : Forces 13 101 14 [1,6,13,11,4,8,9,0,10,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x64c524c928389418420a),(666,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step362376 : Forces 13 101 14 [1,6,0,11,4,8,9,13,10,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step362377 : Forces 13 101 14 [1,6,0,11,4,8,9,0,10,13,2,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step277864 : Forces 13 101 13 [1,6,0,11,4,8,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step362374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362376⟩, True.intro⟩, step362377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190173 : Forces 13 101 12 [1,6,0,11,4,8,9,0,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277864
  decide +kernel

theorem step190174 : Forces 13 101 12 [1,6,0,0,4,8,9,11,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step190175 : Forces 13 101 12 [1,6,0,0,4,8,9,0,10,11,2,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step119505 : Forces 13 101 11 [1,6,0,0,4,8,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step190171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190172⟩, step190173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190174⟩, True.intro⟩, step190175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119506 : Forces 13 101 11 [1,6,0,0,4,8,9,0,0,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step64933 : Forces 13 101 10 [1,6,0,0,4,8,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119502⟩, step119503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119504⟩, step119505⟩, step119506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119507 : Forces 13 101 11 [1,6,0,0,4,8,0,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step190176 : Forces 13 101 12 [1,6,10,0,4,8,0,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step190177 : Forces 13 101 12 [1,6,10,11,4,8,0,9,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step362378 : Forces 13 101 14 [1,6,10,0,4,8,11,9,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step362379 : Forces 13 101 14 [1,6,10,13,4,8,11,9,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step410786 : Forces 13 101 15 [1,6,10,0,4,8,11,9,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410787 : Forces 13 101 15 [1,6,10,14,4,8,11,9,13,0,2,3] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step410788 : Forces 13 101 15 [1,6,10,0,4,8,11,9,13,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step362380 : Forces 13 101 14 [1,6,10,0,4,8,11,9,13,0,2,3] [] Required := by
  refine splitGap ?_ step410786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362381 : Forces 13 101 14 [1,6,10,0,4,8,11,9,0,13,2,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step277865 : Forces 13 101 13 [1,6,10,0,4,8,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step362378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362380⟩, step362381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190178 : Forces 13 101 12 [1,6,10,0,4,8,11,9,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277865
  decide +kernel

theorem step362382 : Forces 13 101 14 [1,6,10,0,4,8,0,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362383 : Forces 13 101 14 [1,6,10,13,4,8,0,9,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step410789 : Forces 13 101 15 [1,6,10,0,4,8,13,9,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410790 : Forces 13 101 15 [1,6,10,14,4,8,13,9,11,0,2,3] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step410791 : Forces 13 101 15 [1,6,10,0,4,8,13,9,11,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step362384 : Forces 13 101 14 [1,6,10,0,4,8,13,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step410789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410792 : Forces 13 101 15 [1,6,10,0,4,8,0,9,11,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step410793 : Forces 13 101 15 [1,6,10,14,4,8,0,9,11,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step410794 : Forces 13 101 15 [1,6,10,0,4,8,14,9,11,13,2,3] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step362385 : Forces 13 101 14 [1,6,10,0,4,8,0,9,11,13,2,3] [] Required := by
  refine splitGap ?_ step410792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410793⟩, True.intro⟩, True.intro⟩, step410794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277866 : Forces 13 101 13 [1,6,10,0,4,8,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step362382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362383⟩, True.intro⟩, True.intro⟩, step362384⟩, True.intro⟩, True.intro⟩, step362385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190179 : Forces 13 101 12 [1,6,10,0,4,8,0,9,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277866
  decide +kernel

theorem step190180 : Forces 13 101 12 [1,6,10,0,4,8,0,9,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step119508 : Forces 13 101 11 [1,6,10,0,4,8,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step190176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190177⟩, True.intro⟩, True.intro⟩, step190178⟩, True.intro⟩, step190179⟩, step190180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190181 : Forces 13 101 12 [1,6,0,10,4,8,0,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step190182 : Forces 13 101 12 [1,6,11,10,4,8,0,9,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step362386 : Forces 13 101 14 [1,6,0,10,4,8,11,9,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step362387 : Forces 13 101 14 [1,6,13,10,4,8,11,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step362388 : Forces 13 101 14 [1,6,0,10,4,8,11,9,13,0,2,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step445579 : Forces 13 101 17 [1,6,0,10,4,8,11,9,0,13,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445580 : Forces 13 101 17 [1,6,16,10,4,8,11,9,0,13,2,3] [] Required := by
  refine collision 1 4 4 8 32 ?_
  decide +kernel

theorem step449517 : Forces 13 101 18 [1,6,0,10,4,8,11,9,16,13,2,3] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449518 : Forces 13 101 18 [1,6,17,10,4,8,11,9,16,13,2,3] [] Required := by
  refine collision 0 4 8 12 34 ?_
  decide +kernel

theorem step445581 : Forces 13 101 17 [1,6,0,10,4,8,11,9,16,13,2,3] [] Required := by
  refine splitGap ?_ step449517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435239 : Forces 13 101 16 [1,6,0,10,4,8,11,9,0,13,2,3] [] Required := by
  refine splitGap ?_ step445579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410795 : Forces 13 101 15 [1,6,0,10,4,8,11,9,0,13,2,3] [] Required := by
  refine advance 9 11 ?_ step435239
  decide +kernel

theorem step362389 : Forces 13 101 14 [1,6,0,10,4,8,11,9,0,13,2,3] [] Required := by
  refine advance 3 5 ?_ step410795
  decide +kernel

theorem step277867 : Forces 13 101 13 [1,6,0,10,4,8,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step362386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362388⟩, step362389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190183 : Forces 13 101 12 [1,6,0,10,4,8,11,9,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277867
  decide +kernel

theorem step362390 : Forces 13 101 14 [1,6,0,10,4,8,0,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step362391 : Forces 13 101 14 [1,6,13,10,4,8,0,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step362392 : Forces 13 101 14 [1,6,0,10,4,8,13,9,11,0,2,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step445582 : Forces 13 101 17 [1,6,0,10,4,8,0,9,11,13,2,3] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step445583 : Forces 13 101 17 [1,6,16,10,4,8,0,9,11,13,2,3] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step445584 : Forces 13 101 17 [1,6,0,10,4,8,16,9,11,13,2,3] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step435240 : Forces 13 101 16 [1,6,0,10,4,8,0,9,11,13,2,3] [] Required := by
  refine splitGap ?_ step445582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410796 : Forces 13 101 15 [1,6,0,10,4,8,0,9,11,13,2,3] [] Required := by
  refine advance 9 11 ?_ step435240
  decide +kernel

theorem step362393 : Forces 13 101 14 [1,6,0,10,4,8,0,9,11,13,2,3] [] Required := by
  refine advance 3 5 ?_ step410796
  decide +kernel

theorem step277868 : Forces 13 101 13 [1,6,0,10,4,8,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step362390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362392⟩, True.intro⟩, True.intro⟩, step362393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190184 : Forces 13 101 12 [1,6,0,10,4,8,0,9,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277868
  decide +kernel

theorem step190185 : Forces 13 101 12 [1,6,0,10,4,8,0,9,0,11,2,3] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0990730839439c834618830c2),(769,p 0x12948739c18c6),(2308,p 0x94a439ce),(769,p 0x39ce)] ?_
  decide +kernel

theorem step119509 : Forces 13 101 11 [1,6,0,10,4,8,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step190181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190183⟩, True.intro⟩, step190184⟩, step190185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190186 : Forces 13 101 12 [1,6,0,0,4,8,10,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step190187 : Forces 13 101 12 [1,6,11,0,4,8,10,9,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step362394 : Forces 13 101 14 [1,6,0,11,4,8,10,9,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step362395 : Forces 13 101 14 [1,6,13,11,4,8,10,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step362396 : Forces 13 101 14 [1,6,0,11,4,8,10,9,13,0,2,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step362397 : Forces 13 101 14 [1,6,0,11,4,8,10,9,0,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step277869 : Forces 13 101 13 [1,6,0,11,4,8,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step362394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362396⟩, step362397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190188 : Forces 13 101 12 [1,6,0,11,4,8,10,9,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277869
  decide +kernel

theorem step362398 : Forces 13 101 14 [1,6,0,0,4,8,10,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step362399 : Forces 13 101 14 [1,6,13,0,4,8,10,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step410797 : Forces 13 101 15 [1,6,0,13,4,8,10,9,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410798 : Forces 13 101 15 [1,6,14,13,4,8,10,9,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step410799 : Forces 13 101 15 [1,6,0,13,4,8,10,9,11,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step362400 : Forces 13 101 14 [1,6,0,13,4,8,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step410797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362401 : Forces 13 101 14 [1,6,0,0,4,8,10,9,11,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step277870 : Forces 13 101 13 [1,6,0,0,4,8,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step362398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362399⟩, step362400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190189 : Forces 13 101 12 [1,6,0,0,4,8,10,9,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277870
  decide +kernel

theorem step410800 : Forces 13 101 15 [1,6,0,0,4,8,10,9,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step410801 : Forces 13 101 15 [1,6,14,0,4,8,10,9,0,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x5494a02908),(1,p 0x94a42908)] ?_
  decide +kernel

theorem step410802 : Forces 13 101 15 [1,6,0,14,4,8,10,9,0,11,2,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step410803 : Forces 13 101 15 [1,6,0,0,4,8,10,9,14,11,2,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step362402 : Forces 13 101 14 [1,6,0,0,4,8,10,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step410800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410801⟩, step410802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277871 : Forces 13 101 13 [1,6,0,0,4,8,10,9,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362402
  decide +kernel

theorem step190190 : Forces 13 101 12 [1,6,0,0,4,8,10,9,0,11,2,3] [] Required := by
  refine advance 4 6 ?_ step277871
  decide +kernel

theorem step119510 : Forces 13 101 11 [1,6,0,0,4,8,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step190186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190187⟩, step190188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190189⟩, step190190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190191 : Forces 13 101 12 [1,6,0,0,4,8,0,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step362403 : Forces 13 101 14 [1,6,11,0,4,8,0,9,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362404 : Forces 13 101 14 [1,6,11,13,4,8,0,9,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step410804 : Forces 13 101 15 [1,6,11,0,4,8,13,9,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410805 : Forces 13 101 15 [1,6,11,14,4,8,13,9,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step410806 : Forces 13 101 15 [1,6,11,0,4,8,13,9,10,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step362405 : Forces 13 101 14 [1,6,11,0,4,8,13,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step410804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362406 : Forces 13 101 14 [1,6,11,0,4,8,0,9,10,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step277872 : Forces 13 101 13 [1,6,11,0,4,8,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step362403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362404⟩, True.intro⟩, True.intro⟩, step362405⟩, True.intro⟩, True.intro⟩, step362406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190192 : Forces 13 101 12 [1,6,11,0,4,8,0,9,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277872
  decide +kernel

theorem step362407 : Forces 13 101 14 [1,6,0,11,4,8,0,9,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step362408 : Forces 13 101 14 [1,6,13,11,4,8,0,9,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step410807 : Forces 13 101 15 [1,6,0,11,4,8,13,9,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410808 : Forces 13 101 15 [1,6,14,11,4,8,13,9,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step410809 : Forces 13 101 15 [1,6,0,11,4,8,13,9,10,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step362409 : Forces 13 101 14 [1,6,0,11,4,8,13,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step410807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362410 : Forces 13 101 14 [1,6,0,11,4,8,0,9,10,13,2,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step277873 : Forces 13 101 13 [1,6,0,11,4,8,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step362407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362409⟩, True.intro⟩, True.intro⟩, step362410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190193 : Forces 13 101 12 [1,6,0,11,4,8,0,9,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277873
  decide +kernel

theorem step190194 : Forces 13 101 12 [1,6,0,0,4,8,11,9,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step410810 : Forces 13 101 15 [1,6,0,0,4,8,0,9,10,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step410811 : Forces 13 101 15 [1,6,14,0,4,8,0,9,10,11,2,3] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step410812 : Forces 13 101 15 [1,6,0,14,4,8,0,9,10,11,2,3] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step410813 : Forces 13 101 15 [1,6,0,0,4,8,14,9,10,11,2,3] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step362411 : Forces 13 101 14 [1,6,0,0,4,8,0,9,10,11,2,3] [] Required := by
  refine splitGap ?_ step410810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410811⟩, step410812⟩, True.intro⟩, True.intro⟩, step410813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277874 : Forces 13 101 13 [1,6,0,0,4,8,0,9,10,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362411
  decide +kernel

theorem step190195 : Forces 13 101 12 [1,6,0,0,4,8,0,9,10,11,2,3] [] Required := by
  refine advance 4 6 ?_ step277874
  decide +kernel

theorem step119511 : Forces 13 101 11 [1,6,0,0,4,8,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step190191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190192⟩, step190193⟩, True.intro⟩, True.intro⟩, step190194⟩, True.intro⟩, True.intro⟩, step190195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119512 : Forces 13 101 11 [1,6,0,0,4,8,0,9,0,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step64934 : Forces 13 101 10 [1,6,0,0,4,8,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step119507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119508⟩, step119509⟩, True.intro⟩, True.intro⟩, step119510⟩, True.intro⟩, step119511⟩, step119512⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
