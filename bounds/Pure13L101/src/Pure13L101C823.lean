import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32072 : Forces 13 101 9 [1,3,0,0,5,0,0,6,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step124557 : Forces 13 101 11 [1,3,8,0,5,0,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step124558 : Forces 13 101 11 [1,3,8,10,5,0,0,6,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step124559 : Forces 13 101 11 [1,3,8,0,5,10,0,6,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step124560 : Forces 13 101 11 [1,3,8,0,5,0,10,6,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step124561 : Forces 13 101 11 [1,3,8,0,5,0,0,6,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step124562 : Forces 13 101 11 [1,3,8,0,5,0,0,6,0,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step68225 : Forces 13 101 10 [1,3,8,0,5,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step124557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124558⟩, True.intro⟩, step124559⟩, step124560⟩, True.intro⟩, step124561⟩, step124562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32073 : Forces 13 101 9 [1,3,8,0,5,0,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68225
  decide +kernel

theorem step124563 : Forces 13 101 11 [1,3,0,8,5,0,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step124564 : Forces 13 101 11 [1,3,10,8,5,0,0,6,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step198397 : Forces 13 101 12 [1,3,0,8,5,10,0,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step198398 : Forces 13 101 12 [1,3,11,8,5,10,0,6,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step288233 : Forces 13 101 13 [1,3,0,8,5,10,11,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step288234 : Forces 13 101 13 [1,3,12,8,5,10,11,6,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step288235 : Forces 13 101 13 [1,3,0,8,5,10,11,6,12,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step288236 : Forces 13 101 13 [1,3,0,8,5,10,11,6,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step198399 : Forces 13 101 12 [1,3,0,8,5,10,11,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step288233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288235⟩, step288236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288237 : Forces 13 101 13 [1,3,0,8,5,10,0,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step288238 : Forces 13 101 13 [1,3,12,8,5,10,0,6,11,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step288239 : Forces 13 101 13 [1,3,0,8,5,10,12,6,11,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step288240 : Forces 13 101 13 [1,3,0,8,5,10,0,6,11,12,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step198400 : Forces 13 101 12 [1,3,0,8,5,10,0,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step288237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288239⟩, True.intro⟩, True.intro⟩, step288240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288241 : Forces 13 101 13 [1,3,0,8,5,10,0,6,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step288242 : Forces 13 101 13 [1,3,12,8,5,10,0,6,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step288243 : Forces 13 101 13 [1,3,0,8,5,10,12,6,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step288244 : Forces 13 101 13 [1,3,0,8,5,10,0,6,12,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step198401 : Forces 13 101 12 [1,3,0,8,5,10,0,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step288241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288243⟩, True.intro⟩, step288244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124565 : Forces 13 101 11 [1,3,0,8,5,10,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step198397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198399⟩, True.intro⟩, step198400⟩, step198401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198402 : Forces 13 101 12 [1,3,0,8,5,0,10,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step198403 : Forces 13 101 12 [1,3,11,8,5,0,10,6,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step198404 : Forces 13 101 12 [1,3,0,8,5,11,10,6,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step288245 : Forces 13 101 13 [1,3,0,8,5,0,10,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288246 : Forces 13 101 13 [1,3,12,8,5,0,10,6,11,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step288247 : Forces 13 101 13 [1,3,0,8,5,12,10,6,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step413692 : Forces 13 101 15 [1,3,0,8,5,0,10,6,11,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413693 : Forces 13 101 15 [1,3,14,8,5,0,10,6,11,12,7,2] [] Required := by
  refine collision 1 5 8 11 30 ?_
  decide +kernel

theorem step413694 : Forces 13 101 15 [1,3,0,8,5,14,10,6,11,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step368108 : Forces 13 101 14 [1,3,0,8,5,0,10,6,11,12,7,2] [] Required := by
  refine splitGap ?_ step413692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413693⟩, True.intro⟩, True.intro⟩, step413694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288248 : Forces 13 101 13 [1,3,0,8,5,0,10,6,11,12,7,2] [] Required := by
  refine advance 3 5 ?_ step368108
  decide +kernel

theorem step198405 : Forces 13 101 12 [1,3,0,8,5,0,10,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step288245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288246⟩, True.intro⟩, True.intro⟩, step288247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288249 : Forces 13 101 13 [1,3,0,8,5,0,10,6,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step288250 : Forces 13 101 13 [1,3,12,8,5,0,10,6,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step413695 : Forces 13 101 15 [1,3,0,8,5,12,10,6,0,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413696 : Forces 13 101 15 [1,3,14,8,5,12,10,6,0,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step413697 : Forces 13 101 15 [1,3,0,8,5,12,10,6,14,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step368109 : Forces 13 101 14 [1,3,0,8,5,12,10,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step413695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288251 : Forces 13 101 13 [1,3,0,8,5,12,10,6,0,11,7,2] [] Required := by
  refine advance 3 5 ?_ step368109
  decide +kernel

theorem step288252 : Forces 13 101 13 [1,3,0,8,5,0,10,6,12,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step198406 : Forces 13 101 12 [1,3,0,8,5,0,10,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step288249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288250⟩, True.intro⟩, True.intro⟩, step288251⟩, True.intro⟩, True.intro⟩, step288252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124566 : Forces 13 101 11 [1,3,0,8,5,0,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step198402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198403⟩, True.intro⟩, True.intro⟩, step198404⟩, True.intro⟩, True.intro⟩, step198405⟩, step198406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198407 : Forces 13 101 12 [1,3,0,8,5,0,0,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step198408 : Forces 13 101 12 [1,3,11,8,5,0,0,6,10,0,7,2] [] Required := by
  refine priced 6 [(1,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step198409 : Forces 13 101 12 [1,3,0,8,5,11,0,6,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step288253 : Forces 13 101 13 [1,3,0,8,5,0,11,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288254 : Forces 13 101 13 [1,3,12,8,5,0,11,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step288255 : Forces 13 101 13 [1,3,0,8,5,12,11,6,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step413698 : Forces 13 101 15 [1,3,0,8,5,0,11,6,10,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413699 : Forces 13 101 15 [1,3,14,8,5,0,11,6,10,12,7,2] [] Required := by
  refine collision 0 5 8 12 31 ?_
  decide +kernel

theorem step413700 : Forces 13 101 15 [1,3,0,8,5,14,11,6,10,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step368110 : Forces 13 101 14 [1,3,0,8,5,0,11,6,10,12,7,2] [] Required := by
  refine splitGap ?_ step413698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413699⟩, True.intro⟩, True.intro⟩, step413700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288256 : Forces 13 101 13 [1,3,0,8,5,0,11,6,10,12,7,2] [] Required := by
  refine advance 3 5 ?_ step368110
  decide +kernel

theorem step198410 : Forces 13 101 12 [1,3,0,8,5,0,11,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step288253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288254⟩, True.intro⟩, True.intro⟩, step288255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288257 : Forces 13 101 13 [1,3,0,8,5,0,0,6,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step288258 : Forces 13 101 13 [1,3,12,8,5,0,0,6,10,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step413701 : Forces 13 101 15 [1,3,0,8,5,12,0,6,10,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413702 : Forces 13 101 15 [1,3,14,8,5,12,0,6,10,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step413703 : Forces 13 101 15 [1,3,0,8,5,12,14,6,10,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step368111 : Forces 13 101 14 [1,3,0,8,5,12,0,6,10,11,7,2] [] Required := by
  refine splitGap ?_ step413701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288259 : Forces 13 101 13 [1,3,0,8,5,12,0,6,10,11,7,2] [] Required := by
  refine advance 3 5 ?_ step368111
  decide +kernel

theorem step288260 : Forces 13 101 13 [1,3,0,8,5,0,12,6,10,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step198411 : Forces 13 101 12 [1,3,0,8,5,0,0,6,10,11,7,2] [] Required := by
  refine splitGap ?_ step288257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288258⟩, True.intro⟩, True.intro⟩, step288259⟩, step288260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124567 : Forces 13 101 11 [1,3,0,8,5,0,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step198407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198408⟩, True.intro⟩, True.intro⟩, step198409⟩, step198410⟩, True.intro⟩, True.intro⟩, step198411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198412 : Forces 13 101 12 [1,3,0,8,5,0,0,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step198413 : Forces 13 101 12 [1,3,11,8,5,0,0,6,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step288261 : Forces 13 101 13 [1,3,0,8,5,11,0,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step288262 : Forces 13 101 13 [1,3,12,8,5,11,0,6,0,10,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step413704 : Forces 13 101 15 [1,3,0,8,5,11,12,6,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413705 : Forces 13 101 15 [1,3,14,8,5,11,12,6,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413706 : Forces 13 101 15 [1,3,0,8,5,11,12,6,14,10,7,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step368112 : Forces 13 101 14 [1,3,0,8,5,11,12,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step413704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288263 : Forces 13 101 13 [1,3,0,8,5,11,12,6,0,10,7,2] [] Required := by
  refine advance 3 5 ?_ step368112
  decide +kernel

theorem step413707 : Forces 13 101 15 [1,3,0,8,5,11,0,6,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413708 : Forces 13 101 15 [1,3,14,8,5,11,0,6,12,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413709 : Forces 13 101 15 [1,3,0,8,5,11,14,6,12,10,7,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step368113 : Forces 13 101 14 [1,3,0,8,5,11,0,6,12,10,7,2] [] Required := by
  refine splitGap ?_ step413707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288264 : Forces 13 101 13 [1,3,0,8,5,11,0,6,12,10,7,2] [] Required := by
  refine advance 3 5 ?_ step368113
  decide +kernel

theorem step198414 : Forces 13 101 12 [1,3,0,8,5,11,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step288261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288263⟩, True.intro⟩, step288264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198415 : Forces 13 101 12 [1,3,0,8,5,0,11,6,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step198416 : Forces 13 101 12 [1,3,0,8,5,0,0,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step124568 : Forces 13 101 11 [1,3,0,8,5,0,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step198412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198413⟩, True.intro⟩, True.intro⟩, step198414⟩, step198415⟩, True.intro⟩, step198416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68226 : Forces 13 101 10 [1,3,0,8,5,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step124563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124564⟩, True.intro⟩, True.intro⟩, step124565⟩, step124566⟩, True.intro⟩, step124567⟩, step124568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32074 : Forces 13 101 9 [1,3,0,8,5,0,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68226
  decide +kernel

theorem step124569 : Forces 13 101 11 [1,3,0,0,5,8,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step124570 : Forces 13 101 11 [1,3,10,0,5,8,0,6,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step198417 : Forces 13 101 12 [1,3,0,10,5,8,0,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step198418 : Forces 13 101 12 [1,3,11,10,5,8,0,6,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step288265 : Forces 13 101 13 [1,3,0,10,5,8,11,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step288266 : Forces 13 101 13 [1,3,12,10,5,8,11,6,0,0,7,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step288267 : Forces 13 101 13 [1,3,0,10,5,8,11,6,12,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step288268 : Forces 13 101 13 [1,3,0,10,5,8,11,6,0,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step198419 : Forces 13 101 12 [1,3,0,10,5,8,11,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step288265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288267⟩, step288268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288269 : Forces 13 101 13 [1,3,0,10,5,8,0,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step288270 : Forces 13 101 13 [1,3,12,10,5,8,0,6,11,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step288271 : Forces 13 101 13 [1,3,0,10,5,8,12,6,11,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step288272 : Forces 13 101 13 [1,3,0,10,5,8,0,6,11,12,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step198420 : Forces 13 101 12 [1,3,0,10,5,8,0,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step288269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288271⟩, True.intro⟩, True.intro⟩, step288272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288273 : Forces 13 101 13 [1,3,0,10,5,8,0,6,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step288274 : Forces 13 101 13 [1,3,12,10,5,8,0,6,0,11,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step288275 : Forces 13 101 13 [1,3,0,10,5,8,12,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step288276 : Forces 13 101 13 [1,3,0,10,5,8,0,6,12,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step198421 : Forces 13 101 12 [1,3,0,10,5,8,0,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step288273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288275⟩, True.intro⟩, step288276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124571 : Forces 13 101 11 [1,3,0,10,5,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step198417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198419⟩, True.intro⟩, step198420⟩, step198421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198422 : Forces 13 101 12 [1,3,0,0,5,8,10,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step198423 : Forces 13 101 12 [1,3,11,0,5,8,10,6,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step198424 : Forces 13 101 12 [1,3,0,11,5,8,10,6,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step288277 : Forces 13 101 13 [1,3,0,0,5,8,10,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288278 : Forces 13 101 13 [1,3,12,0,5,8,10,6,11,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step288279 : Forces 13 101 13 [1,3,0,12,5,8,10,6,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step288280 : Forces 13 101 13 [1,3,0,0,5,8,10,6,11,12,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step198425 : Forces 13 101 12 [1,3,0,0,5,8,10,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step288277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288278⟩, step288279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198426 : Forces 13 101 12 [1,3,0,0,5,8,10,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step124572 : Forces 13 101 11 [1,3,0,0,5,8,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step198422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198423⟩, step198424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198425⟩, step198426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198427 : Forces 13 101 12 [1,3,0,0,5,8,0,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step288281 : Forces 13 101 13 [1,3,11,0,5,8,0,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step288282 : Forces 13 101 13 [1,3,11,12,5,8,0,6,10,0,7,2] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step288283 : Forces 13 101 13 [1,3,11,0,5,8,12,6,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step449615 : Forces 13 101 18 [1,3,11,0,5,8,0,6,10,12,7,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449616 : Forces 13 101 18 [1,3,11,17,5,8,0,6,10,12,7,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step449617 : Forces 13 101 18 [1,3,11,0,5,8,17,6,10,12,7,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step445884 : Forces 13 101 17 [1,3,11,0,5,8,0,6,10,12,7,2] [] Required := by
  refine splitGap ?_ step449615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449616⟩, True.intro⟩, True.intro⟩, step449617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436247 : Forces 13 101 16 [1,3,11,0,5,8,0,6,10,12,7,2] [] Required := by
  refine advance 7 9 ?_ step445884
  decide +kernel

theorem step413710 : Forces 13 101 15 [1,3,11,0,5,8,0,6,10,12,7,2] [] Required := by
  refine advance 0 3 ?_ step436247
  decide +kernel

theorem step368114 : Forces 13 101 14 [1,3,11,0,5,8,0,6,10,12,7,2] [] Required := by
  refine advance 1 3 ?_ step413710
  decide +kernel

theorem step288284 : Forces 13 101 13 [1,3,11,0,5,8,0,6,10,12,7,2] [] Required := by
  refine advance 4 6 ?_ step368114
  decide +kernel

theorem step198428 : Forces 13 101 12 [1,3,11,0,5,8,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step288281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288282⟩, True.intro⟩, True.intro⟩, step288283⟩, True.intro⟩, True.intro⟩, step288284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198429 : Forces 13 101 12 [1,3,0,11,5,8,0,6,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step288285 : Forces 13 101 13 [1,3,0,0,5,8,11,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288286 : Forces 13 101 13 [1,3,12,0,5,8,11,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step288287 : Forces 13 101 13 [1,3,0,12,5,8,11,6,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step288288 : Forces 13 101 13 [1,3,0,0,5,8,11,6,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step198430 : Forces 13 101 12 [1,3,0,0,5,8,11,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step288285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288286⟩, step288287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288289 : Forces 13 101 13 [1,3,0,0,5,8,0,6,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step288290 : Forces 13 101 13 [1,3,12,0,5,8,0,6,10,11,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step413711 : Forces 13 101 15 [1,3,0,12,5,8,0,6,10,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413712 : Forces 13 101 15 [1,3,14,12,5,8,0,6,10,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step413713 : Forces 13 101 15 [1,3,0,12,5,8,14,6,10,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step368115 : Forces 13 101 14 [1,3,0,12,5,8,0,6,10,11,7,2] [] Required := by
  refine splitGap ?_ step413711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288291 : Forces 13 101 13 [1,3,0,12,5,8,0,6,10,11,7,2] [] Required := by
  refine advance 4 6 ?_ step368115
  decide +kernel

theorem step288292 : Forces 13 101 13 [1,3,0,0,5,8,12,6,10,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step198431 : Forces 13 101 12 [1,3,0,0,5,8,0,6,10,11,7,2] [] Required := by
  refine splitGap ?_ step288289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288290⟩, step288291⟩, True.intro⟩, True.intro⟩, step288292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124573 : Forces 13 101 11 [1,3,0,0,5,8,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step198427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198428⟩, step198429⟩, True.intro⟩, True.intro⟩, step198430⟩, True.intro⟩, True.intro⟩, step198431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198432 : Forces 13 101 12 [1,3,0,0,5,8,0,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step288293 : Forces 13 101 13 [1,3,11,0,5,8,0,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step288294 : Forces 13 101 13 [1,3,11,12,5,8,0,6,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step288295 : Forces 13 101 13 [1,3,11,0,5,8,12,6,0,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step288296 : Forces 13 101 13 [1,3,11,0,5,8,0,6,12,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step198433 : Forces 13 101 12 [1,3,11,0,5,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step288293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288294⟩, True.intro⟩, True.intro⟩, step288295⟩, True.intro⟩, step288296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288297 : Forces 13 101 13 [1,3,0,11,5,8,0,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step288298 : Forces 13 101 13 [1,3,12,11,5,8,0,6,0,10,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step413714 : Forces 13 101 15 [1,3,0,11,5,8,12,6,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413715 : Forces 13 101 15 [1,3,14,11,5,8,12,6,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413716 : Forces 13 101 15 [1,3,0,11,5,8,12,6,14,10,7,2] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step368116 : Forces 13 101 14 [1,3,0,11,5,8,12,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step413714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288299 : Forces 13 101 13 [1,3,0,11,5,8,12,6,0,10,7,2] [] Required := by
  refine advance 4 6 ?_ step368116
  decide +kernel

theorem step413717 : Forces 13 101 15 [1,3,0,11,5,8,0,6,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413718 : Forces 13 101 15 [1,3,14,11,5,8,0,6,12,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413719 : Forces 13 101 15 [1,3,0,11,5,8,14,6,12,10,7,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step368117 : Forces 13 101 14 [1,3,0,11,5,8,0,6,12,10,7,2] [] Required := by
  refine splitGap ?_ step413717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288300 : Forces 13 101 13 [1,3,0,11,5,8,0,6,12,10,7,2] [] Required := by
  refine advance 4 6 ?_ step368117
  decide +kernel

theorem step198434 : Forces 13 101 12 [1,3,0,11,5,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step288297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288299⟩, True.intro⟩, step288300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198435 : Forces 13 101 12 [1,3,0,0,5,8,11,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step198436 : Forces 13 101 12 [1,3,0,0,5,8,0,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step124574 : Forces 13 101 11 [1,3,0,0,5,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step198432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198433⟩, step198434⟩, True.intro⟩, True.intro⟩, step198435⟩, True.intro⟩, step198436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68227 : Forces 13 101 10 [1,3,0,0,5,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step124569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124570⟩, step124571⟩, True.intro⟩, True.intro⟩, step124572⟩, True.intro⟩, step124573⟩, step124574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32075 : Forces 13 101 9 [1,3,0,0,5,8,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68227
  decide +kernel

theorem step124575 : Forces 13 101 11 [1,3,0,0,5,0,8,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step124576 : Forces 13 101 11 [1,3,10,0,5,0,8,6,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step198437 : Forces 13 101 12 [1,3,0,10,5,0,8,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step198438 : Forces 13 101 12 [1,3,11,10,5,0,8,6,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step288301 : Forces 13 101 13 [1,3,0,10,5,11,8,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step288302 : Forces 13 101 13 [1,3,12,10,5,11,8,6,0,0,7,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step288303 : Forces 13 101 13 [1,3,0,10,5,11,8,6,12,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step288304 : Forces 13 101 13 [1,3,0,10,5,11,8,6,0,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step198439 : Forces 13 101 12 [1,3,0,10,5,11,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step288301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288303⟩, step288304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288305 : Forces 13 101 13 [1,3,0,10,5,0,8,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288306 : Forces 13 101 13 [1,3,12,10,5,0,8,6,11,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step288307 : Forces 13 101 13 [1,3,0,10,5,12,8,6,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step368118 : Forces 13 101 14 [1,3,0,10,5,0,8,6,11,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step368119 : Forces 13 101 14 [1,3,13,10,5,0,8,6,11,12,7,2] [] Required := by
  refine collision 0 5 8 12 32 ?_
  decide +kernel

theorem step368120 : Forces 13 101 14 [1,3,0,10,5,13,8,6,11,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step288308 : Forces 13 101 13 [1,3,0,10,5,0,8,6,11,12,7,2] [] Required := by
  refine splitGap ?_ step368118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368119⟩, True.intro⟩, True.intro⟩, step368120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198440 : Forces 13 101 12 [1,3,0,10,5,0,8,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step288305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288306⟩, True.intro⟩, True.intro⟩, step288307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288309 : Forces 13 101 13 [1,3,0,10,5,0,8,6,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step288310 : Forces 13 101 13 [1,3,12,10,5,0,8,6,0,11,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step288311 : Forces 13 101 13 [1,3,0,10,5,12,8,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step288312 : Forces 13 101 13 [1,3,0,10,5,0,8,6,12,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step198441 : Forces 13 101 12 [1,3,0,10,5,0,8,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step288309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288310⟩, True.intro⟩, True.intro⟩, step288311⟩, True.intro⟩, True.intro⟩, step288312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124577 : Forces 13 101 11 [1,3,0,10,5,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step198437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198438⟩, True.intro⟩, True.intro⟩, step198439⟩, True.intro⟩, True.intro⟩, step198440⟩, step198441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198442 : Forces 13 101 12 [1,3,0,0,5,10,8,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step198443 : Forces 13 101 12 [1,3,11,0,5,10,8,6,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step288313 : Forces 13 101 13 [1,3,0,11,5,10,8,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step288314 : Forces 13 101 13 [1,3,12,11,5,10,8,6,0,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step288315 : Forces 13 101 13 [1,3,0,11,5,10,8,6,12,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step368121 : Forces 13 101 14 [1,3,0,11,5,10,8,6,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step368122 : Forces 13 101 14 [1,3,13,11,5,10,8,6,0,12,7,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step368123 : Forces 13 101 14 [1,3,0,11,5,10,8,6,13,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step288316 : Forces 13 101 13 [1,3,0,11,5,10,8,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step368121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198444 : Forces 13 101 12 [1,3,0,11,5,10,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step288313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288315⟩, step288316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288317 : Forces 13 101 13 [1,3,0,0,5,10,8,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288318 : Forces 13 101 13 [1,3,12,0,5,10,8,6,11,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step288319 : Forces 13 101 13 [1,3,0,12,5,10,8,6,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step288320 : Forces 13 101 13 [1,3,0,0,5,10,8,6,11,12,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step198445 : Forces 13 101 12 [1,3,0,0,5,10,8,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step288317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288318⟩, step288319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198446 : Forces 13 101 12 [1,3,0,0,5,10,8,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step124578 : Forces 13 101 11 [1,3,0,0,5,10,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step198442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198443⟩, step198444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198445⟩, step198446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198447 : Forces 13 101 12 [1,3,0,0,5,0,8,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step198448 : Forces 13 101 12 [1,3,11,0,5,0,8,6,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step198449 : Forces 13 101 12 [1,3,0,11,5,0,8,6,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step198450 : Forces 13 101 12 [1,3,0,0,5,11,8,6,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step288321 : Forces 13 101 13 [1,3,0,0,5,0,8,6,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step288322 : Forces 13 101 13 [1,3,12,0,5,0,8,6,10,11,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step288323 : Forces 13 101 13 [1,3,0,12,5,0,8,6,10,11,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step288324 : Forces 13 101 13 [1,3,0,0,5,12,8,6,10,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step198451 : Forces 13 101 12 [1,3,0,0,5,0,8,6,10,11,7,2] [] Required := by
  refine splitGap ?_ step288321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288322⟩, step288323⟩, True.intro⟩, step288324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124579 : Forces 13 101 11 [1,3,0,0,5,0,8,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step198447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198448⟩, step198449⟩, True.intro⟩, step198450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198452 : Forces 13 101 12 [1,3,0,0,5,0,8,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step198453 : Forces 13 101 12 [1,3,11,0,5,0,8,6,0,10,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step288325 : Forces 13 101 13 [1,3,0,11,5,0,8,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step288326 : Forces 13 101 13 [1,3,12,11,5,0,8,6,0,10,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step288327 : Forces 13 101 13 [1,3,0,11,5,12,8,6,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step368124 : Forces 13 101 14 [1,3,0,11,5,0,8,6,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step368125 : Forces 13 101 14 [1,3,13,11,5,0,8,6,12,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368126 : Forces 13 101 14 [1,3,0,11,5,13,8,6,12,10,7,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step288328 : Forces 13 101 13 [1,3,0,11,5,0,8,6,12,10,7,2] [] Required := by
  refine splitGap ?_ step368124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368125⟩, True.intro⟩, True.intro⟩, step368126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198454 : Forces 13 101 12 [1,3,0,11,5,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step288325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288326⟩, True.intro⟩, True.intro⟩, step288327⟩, True.intro⟩, True.intro⟩, step288328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198455 : Forces 13 101 12 [1,3,0,0,5,11,8,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step198456 : Forces 13 101 12 [1,3,0,0,5,0,8,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step124580 : Forces 13 101 11 [1,3,0,0,5,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step198452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198453⟩, step198454⟩, True.intro⟩, step198455⟩, True.intro⟩, True.intro⟩, step198456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68228 : Forces 13 101 10 [1,3,0,0,5,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step124575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124576⟩, step124577⟩, True.intro⟩, step124578⟩, True.intro⟩, True.intro⟩, step124579⟩, step124580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32076 : Forces 13 101 9 [1,3,0,0,5,0,8,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68228
  decide +kernel

theorem step124581 : Forces 13 101 11 [1,3,0,0,5,0,0,6,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step124582 : Forces 13 101 11 [1,3,10,0,5,0,0,6,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step198457 : Forces 13 101 12 [1,3,0,10,5,0,0,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step198458 : Forces 13 101 12 [1,3,11,10,5,0,0,6,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step288329 : Forces 13 101 13 [1,3,0,10,5,11,0,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step288330 : Forces 13 101 13 [1,3,12,10,5,11,0,6,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step288331 : Forces 13 101 13 [1,3,0,10,5,11,12,6,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step288332 : Forces 13 101 13 [1,3,0,10,5,11,0,6,8,12,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step198459 : Forces 13 101 12 [1,3,0,10,5,11,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step288329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288331⟩, True.intro⟩, True.intro⟩, step288332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288333 : Forces 13 101 13 [1,3,0,10,5,0,11,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288334 : Forces 13 101 13 [1,3,12,10,5,0,11,6,8,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step288335 : Forces 13 101 13 [1,3,0,10,5,12,11,6,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step288336 : Forces 13 101 13 [1,3,0,10,5,0,11,6,8,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step198460 : Forces 13 101 12 [1,3,0,10,5,0,11,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step288333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288334⟩, True.intro⟩, True.intro⟩, step288335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288337 : Forces 13 101 13 [1,3,0,10,5,0,0,6,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step288338 : Forces 13 101 13 [1,3,12,10,5,0,0,6,8,11,7,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step368127 : Forces 13 101 14 [1,3,0,10,5,12,0,6,8,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step368128 : Forces 13 101 14 [1,3,13,10,5,12,0,6,8,11,7,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step368129 : Forces 13 101 14 [1,3,0,10,5,12,13,6,8,11,7,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step288339 : Forces 13 101 13 [1,3,0,10,5,12,0,6,8,11,7,2] [] Required := by
  refine splitGap ?_ step368127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288340 : Forces 13 101 13 [1,3,0,10,5,0,12,6,8,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step198461 : Forces 13 101 12 [1,3,0,10,5,0,0,6,8,11,7,2] [] Required := by
  refine splitGap ?_ step288337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288338⟩, True.intro⟩, True.intro⟩, step288339⟩, step288340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124583 : Forces 13 101 11 [1,3,0,10,5,0,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step198457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198458⟩, True.intro⟩, True.intro⟩, step198459⟩, step198460⟩, True.intro⟩, True.intro⟩, step198461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198462 : Forces 13 101 12 [1,3,0,0,5,10,0,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step198463 : Forces 13 101 12 [1,3,11,0,5,10,0,6,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step288341 : Forces 13 101 13 [1,3,0,11,5,10,0,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step288342 : Forces 13 101 13 [1,3,12,11,5,10,0,6,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step288343 : Forces 13 101 13 [1,3,0,11,5,10,12,6,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step288344 : Forces 13 101 13 [1,3,0,11,5,10,0,6,8,12,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step198464 : Forces 13 101 12 [1,3,0,11,5,10,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step288341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288343⟩, True.intro⟩, True.intro⟩, step288344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288345 : Forces 13 101 13 [1,3,0,0,5,10,11,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288346 : Forces 13 101 13 [1,3,12,0,5,10,11,6,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step288347 : Forces 13 101 13 [1,3,0,12,5,10,11,6,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step288348 : Forces 13 101 13 [1,3,0,0,5,10,11,6,8,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step198465 : Forces 13 101 12 [1,3,0,0,5,10,11,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step288345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288346⟩, step288347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288349 : Forces 13 101 13 [1,3,0,0,5,10,0,6,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step288350 : Forces 13 101 13 [1,3,12,0,5,10,0,6,8,11,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step368130 : Forces 13 101 14 [1,3,0,12,5,10,0,6,8,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step368131 : Forces 13 101 14 [1,3,13,12,5,10,0,6,8,11,7,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step368132 : Forces 13 101 14 [1,3,0,12,5,10,13,6,8,11,7,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step288351 : Forces 13 101 13 [1,3,0,12,5,10,0,6,8,11,7,2] [] Required := by
  refine splitGap ?_ step368130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288352 : Forces 13 101 13 [1,3,0,0,5,10,12,6,8,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step198466 : Forces 13 101 12 [1,3,0,0,5,10,0,6,8,11,7,2] [] Required := by
  refine splitGap ?_ step288349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288350⟩, step288351⟩, True.intro⟩, True.intro⟩, step288352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124584 : Forces 13 101 11 [1,3,0,0,5,10,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step198462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198463⟩, step198464⟩, True.intro⟩, True.intro⟩, step198465⟩, True.intro⟩, True.intro⟩, step198466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198467 : Forces 13 101 12 [1,3,0,0,5,0,10,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step198468 : Forces 13 101 12 [1,3,11,0,5,0,10,6,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step198469 : Forces 13 101 12 [1,3,0,11,5,0,10,6,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step198470 : Forces 13 101 12 [1,3,0,0,5,11,10,6,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step198471 : Forces 13 101 12 [1,3,0,0,5,0,10,6,8,11,7,2] [] Required := by
  refine priced 9999 [(476,p 0x992628f2c518828c2),(476,p 0x990628d2c518828c2),(477,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step124585 : Forces 13 101 11 [1,3,0,0,5,0,10,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step198467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198468⟩, step198469⟩, True.intro⟩, step198470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198472 : Forces 13 101 12 [1,3,0,0,5,0,0,6,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step198473 : Forces 13 101 12 [1,3,11,0,5,0,0,6,8,10,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step288353 : Forces 13 101 13 [1,3,0,11,5,0,0,6,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step288354 : Forces 13 101 13 [1,3,12,11,5,0,0,6,8,10,7,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step288355 : Forces 13 101 13 [1,3,0,11,5,12,0,6,8,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step288356 : Forces 13 101 13 [1,3,0,11,5,0,12,6,8,10,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step198474 : Forces 13 101 12 [1,3,0,11,5,0,0,6,8,10,7,2] [] Required := by
  refine splitGap ?_ step288353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288354⟩, True.intro⟩, True.intro⟩, step288355⟩, step288356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288357 : Forces 13 101 13 [1,3,0,0,5,11,0,6,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step288358 : Forces 13 101 13 [1,3,12,0,5,11,0,6,8,10,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step288359 : Forces 13 101 13 [1,3,0,12,5,11,0,6,8,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step288360 : Forces 13 101 13 [1,3,0,0,5,11,12,6,8,10,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step198475 : Forces 13 101 12 [1,3,0,0,5,11,0,6,8,10,7,2] [] Required := by
  refine splitGap ?_ step288357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288358⟩, step288359⟩, True.intro⟩, True.intro⟩, step288360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198476 : Forces 13 101 12 [1,3,0,0,5,0,11,6,8,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step124586 : Forces 13 101 11 [1,3,0,0,5,0,0,6,8,10,7,2] [] Required := by
  refine splitGap ?_ step198472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198473⟩, step198474⟩, True.intro⟩, step198475⟩, step198476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68229 : Forces 13 101 10 [1,3,0,0,5,0,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step124581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124582⟩, step124583⟩, True.intro⟩, step124584⟩, step124585⟩, True.intro⟩, True.intro⟩, step124586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32077 : Forces 13 101 9 [1,3,0,0,5,0,0,6,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68229
  decide +kernel

theorem step124587 : Forces 13 101 11 [1,3,0,0,5,0,0,6,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step124588 : Forces 13 101 11 [1,3,10,0,5,0,0,6,0,8,7,2] [] Required := by
  refine priced 4 [(1,p 0xa9294113463142908),(1,p 0x1294913463142908)] ?_
  decide +kernel

theorem step124589 : Forces 13 101 11 [1,3,0,10,5,0,0,6,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step124590 : Forces 13 101 11 [1,3,0,0,5,10,0,6,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step198477 : Forces 13 101 12 [1,3,0,0,5,0,10,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step198478 : Forces 13 101 12 [1,3,11,0,5,0,10,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step198479 : Forces 13 101 12 [1,3,0,11,5,0,10,6,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step198480 : Forces 13 101 12 [1,3,0,0,5,11,10,6,0,8,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step198481 : Forces 13 101 12 [1,3,0,0,5,0,10,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step124591 : Forces 13 101 11 [1,3,0,0,5,0,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step198477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198478⟩, step198479⟩, True.intro⟩, step198480⟩, True.intro⟩, True.intro⟩, step198481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198482 : Forces 13 101 12 [1,3,0,0,5,0,0,6,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step198483 : Forces 13 101 12 [1,3,11,0,5,0,0,6,10,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step198484 : Forces 13 101 12 [1,3,0,11,5,0,0,6,10,8,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step198485 : Forces 13 101 12 [1,3,0,0,5,11,0,6,10,8,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step198486 : Forces 13 101 12 [1,3,0,0,5,0,11,6,10,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step124592 : Forces 13 101 11 [1,3,0,0,5,0,0,6,10,8,7,2] [] Required := by
  refine splitGap ?_ step198482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198483⟩, step198484⟩, True.intro⟩, step198485⟩, step198486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68230 : Forces 13 101 10 [1,3,0,0,5,0,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step124587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124588⟩, step124589⟩, True.intro⟩, step124590⟩, step124591⟩, True.intro⟩, step124592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32078 : Forces 13 101 9 [1,3,0,0,5,0,0,6,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step68230
  decide +kernel

theorem step14418 : Forces 13 101 8 [1,3,0,0,5,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step32072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32073⟩, step32074⟩, True.intro⟩, step32075⟩, step32076⟩, True.intro⟩, step32077⟩, step32078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14419 : Forces 13 101 8 [1,3,0,0,5,0,0,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
