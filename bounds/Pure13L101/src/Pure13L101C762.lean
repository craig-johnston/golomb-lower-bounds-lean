import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step66750 : Forces 13 101 10 [1,6,0,0,0,0,0,8,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step122240 : Forces 13 101 11 [1,6,9,0,0,0,0,8,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a278a41852082902),(1,p 0x1931492689e68841842082102),(1,p 0x314a2279a2908)] ?_
  decide +kernel

theorem step122241 : Forces 13 101 11 [1,6,9,10,0,0,0,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134cf18a40a51852882942),(1,p 0x79a294a),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step195388 : Forces 13 101 12 [1,6,9,0,10,0,0,8,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step195389 : Forces 13 101 12 [1,6,9,11,10,0,0,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step366278 : Forces 13 101 14 [1,6,9,0,10,11,0,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step412790 : Forces 13 101 15 [1,6,9,13,10,11,0,8,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412791 : Forces 13 101 15 [1,6,9,13,10,11,14,8,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step412792 : Forces 13 101 15 [1,6,9,13,10,11,0,8,4,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step366279 : Forces 13 101 14 [1,6,9,13,10,11,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step412790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412791⟩, True.intro⟩, True.intro⟩, step412792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366280 : Forces 13 101 14 [1,6,9,0,10,11,13,8,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step366281 : Forces 13 101 14 [1,6,9,0,10,11,0,8,4,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step284389 : Forces 13 101 13 [1,6,9,0,10,11,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366279⟩, True.intro⟩, True.intro⟩, step366280⟩, True.intro⟩, True.intro⟩, step366281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195390 : Forces 13 101 12 [1,6,9,0,10,11,0,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284389
  decide +kernel

theorem step366282 : Forces 13 101 14 [1,6,9,0,10,0,11,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step366283 : Forces 13 101 14 [1,6,9,13,10,0,11,8,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step366284 : Forces 13 101 14 [1,6,9,0,10,13,11,8,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step366285 : Forces 13 101 14 [1,6,9,0,10,0,11,8,4,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step284390 : Forces 13 101 13 [1,6,9,0,10,0,11,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366283⟩, True.intro⟩, step366284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195391 : Forces 13 101 12 [1,6,9,0,10,0,11,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284390
  decide +kernel

theorem step195392 : Forces 13 101 12 [1,6,9,0,10,0,0,8,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122242 : Forces 13 101 11 [1,6,9,0,10,0,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step195388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195389⟩, True.intro⟩, step195390⟩, step195391⟩, True.intro⟩, True.intro⟩, step195392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195393 : Forces 13 101 12 [1,6,9,0,0,10,0,8,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step195394 : Forces 13 101 12 [1,6,9,11,0,10,0,8,4,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730f18a40a51852882942),(555,p 0x32629231482649cc3c62902946),(2222,p 0x739c294a)] ?_
  decide +kernel

theorem step366286 : Forces 13 101 14 [1,6,9,0,11,10,0,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step412793 : Forces 13 101 15 [1,6,9,13,11,10,0,8,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412794 : Forces 13 101 15 [1,6,9,13,11,10,14,8,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step412795 : Forces 13 101 15 [1,6,9,13,11,10,0,8,4,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step366287 : Forces 13 101 14 [1,6,9,13,11,10,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step412793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412794⟩, True.intro⟩, True.intro⟩, step412795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366288 : Forces 13 101 14 [1,6,9,0,11,10,13,8,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step366289 : Forces 13 101 14 [1,6,9,0,11,10,0,8,4,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step284391 : Forces 13 101 13 [1,6,9,0,11,10,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366287⟩, True.intro⟩, True.intro⟩, step366288⟩, True.intro⟩, True.intro⟩, step366289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195395 : Forces 13 101 12 [1,6,9,0,11,10,0,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284391
  decide +kernel

theorem step195396 : Forces 13 101 12 [1,6,9,0,0,10,11,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231481e68a41842082102),(2,p 0x162108),(1,p 0x294a)] ?_
  decide +kernel

theorem step195397 : Forces 13 101 12 [1,6,9,0,0,10,0,8,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122243 : Forces 13 101 11 [1,6,9,0,0,10,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step195393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195394⟩, step195395⟩, True.intro⟩, step195396⟩, True.intro⟩, True.intro⟩, step195397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195398 : Forces 13 101 12 [1,6,9,0,0,0,10,8,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step195399 : Forces 13 101 12 [1,6,9,11,0,0,10,8,4,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x19314916a4113452902946),(4,p 0x1a294a)] ?_
  decide +kernel

theorem step366290 : Forces 13 101 14 [1,6,9,0,11,0,10,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step366291 : Forces 13 101 14 [1,6,9,13,11,0,10,8,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step412796 : Forces 13 101 15 [1,6,9,0,11,13,10,8,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412797 : Forces 13 101 15 [1,6,9,14,11,13,10,8,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step412798 : Forces 13 101 15 [1,6,9,0,11,13,10,8,4,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step366292 : Forces 13 101 14 [1,6,9,0,11,13,10,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step412796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366293 : Forces 13 101 14 [1,6,9,0,11,0,10,8,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step284392 : Forces 13 101 13 [1,6,9,0,11,0,10,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366291⟩, True.intro⟩, step366292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195400 : Forces 13 101 12 [1,6,9,0,11,0,10,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284392
  decide +kernel

theorem step195401 : Forces 13 101 12 [1,6,9,0,0,11,10,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231481e68a41842082102),(2,p 0x162108),(1,p 0x294a)] ?_
  decide +kernel

theorem step195402 : Forces 13 101 12 [1,6,9,0,0,0,10,8,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122244 : Forces 13 101 11 [1,6,9,0,0,0,10,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step195398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195399⟩, step195400⟩, step195401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122245 : Forces 13 101 11 [1,6,9,0,0,0,0,8,4,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step66751 : Forces 13 101 10 [1,6,9,0,0,0,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step122240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122241⟩, step122242⟩, step122243⟩, step122244⟩, True.intro⟩, True.intro⟩, step122245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122246 : Forces 13 101 11 [1,6,0,9,0,0,0,8,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step122247 : Forces 13 101 11 [1,6,10,9,0,0,0,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134cf18a40a51852882942),(1,p 0x79a294a),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step195403 : Forces 13 101 12 [1,6,0,9,10,0,0,8,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step195404 : Forces 13 101 12 [1,6,11,9,10,0,0,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step366294 : Forces 13 101 14 [1,6,0,9,10,11,0,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step366295 : Forces 13 101 14 [1,6,13,9,10,11,0,8,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step366296 : Forces 13 101 14 [1,6,0,9,10,11,13,8,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step366297 : Forces 13 101 14 [1,6,0,9,10,11,0,8,4,13,2,3] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step284393 : Forces 13 101 13 [1,6,0,9,10,11,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366296⟩, True.intro⟩, True.intro⟩, step366297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195405 : Forces 13 101 12 [1,6,0,9,10,11,0,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284393
  decide +kernel

theorem step195406 : Forces 13 101 12 [1,6,0,9,10,0,11,8,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step195407 : Forces 13 101 12 [1,6,0,9,10,0,0,8,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step122248 : Forces 13 101 11 [1,6,0,9,10,0,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step195403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195404⟩, True.intro⟩, True.intro⟩, step195405⟩, step195406⟩, True.intro⟩, True.intro⟩, step195407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195408 : Forces 13 101 12 [1,6,0,9,0,10,0,8,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step195409 : Forces 13 101 12 [1,6,11,9,0,10,0,8,4,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730f18a40a51852882942),(555,p 0x32629231482649cc3c62902946),(2222,p 0x739c294a)] ?_
  decide +kernel

theorem step366298 : Forces 13 101 14 [1,6,0,9,11,10,0,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step366299 : Forces 13 101 14 [1,6,13,9,11,10,0,8,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step366300 : Forces 13 101 14 [1,6,0,9,11,10,13,8,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step366301 : Forces 13 101 14 [1,6,0,9,11,10,0,8,4,13,2,3] [] Required := by
  refine collision 3 6 7 12 30 ?_
  decide +kernel

theorem step284394 : Forces 13 101 13 [1,6,0,9,11,10,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366300⟩, True.intro⟩, True.intro⟩, step366301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195410 : Forces 13 101 12 [1,6,0,9,11,10,0,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284394
  decide +kernel

theorem step195411 : Forces 13 101 12 [1,6,0,9,0,10,11,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231481e31482c418820c2),(2,p 0x529418c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step195412 : Forces 13 101 12 [1,6,0,9,0,10,0,8,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122249 : Forces 13 101 11 [1,6,0,9,0,10,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step195408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195409⟩, True.intro⟩, step195410⟩, True.intro⟩, step195411⟩, True.intro⟩, True.intro⟩, step195412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195413 : Forces 13 101 12 [1,6,0,9,0,0,10,8,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step195414 : Forces 13 101 12 [1,6,11,9,0,0,10,8,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step366302 : Forces 13 101 14 [1,6,0,9,11,0,10,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366303 : Forces 13 101 14 [1,6,13,9,11,0,10,8,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step412799 : Forces 13 101 15 [1,6,0,9,11,13,10,8,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412800 : Forces 13 101 15 [1,6,14,9,11,13,10,8,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step412801 : Forces 13 101 15 [1,6,0,9,11,13,10,8,4,14,2,3] [] Required := by
  refine collision 5 7 8 12 23 ?_
  decide +kernel

theorem step366304 : Forces 13 101 14 [1,6,0,9,11,13,10,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step412799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366305 : Forces 13 101 14 [1,6,0,9,11,0,10,8,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step284395 : Forces 13 101 13 [1,6,0,9,11,0,10,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366303⟩, True.intro⟩, True.intro⟩, step366304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195415 : Forces 13 101 12 [1,6,0,9,11,0,10,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284395
  decide +kernel

theorem step195416 : Forces 13 101 12 [1,6,0,9,0,11,10,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231481e31482c418820c2),(2,p 0x529418c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step195417 : Forces 13 101 12 [1,6,0,9,0,0,10,8,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step122250 : Forces 13 101 11 [1,6,0,9,0,0,10,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step195413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195414⟩, True.intro⟩, step195415⟩, step195416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122251 : Forces 13 101 11 [1,6,0,9,0,0,0,8,4,10,2,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step66752 : Forces 13 101 10 [1,6,0,9,0,0,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step122246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122247⟩, True.intro⟩, step122248⟩, step122249⟩, step122250⟩, True.intro⟩, True.intro⟩, step122251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122252 : Forces 13 101 11 [1,6,0,0,9,0,0,8,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step195418 : Forces 13 101 12 [1,6,10,0,9,0,0,8,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step195419 : Forces 13 101 12 [1,6,10,11,9,0,0,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step366306 : Forces 13 101 14 [1,6,10,0,9,11,0,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step412802 : Forces 13 101 15 [1,6,10,13,9,11,0,8,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412803 : Forces 13 101 15 [1,6,10,13,9,11,14,8,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step412804 : Forces 13 101 15 [1,6,10,13,9,11,0,8,4,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step366307 : Forces 13 101 14 [1,6,10,13,9,11,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step412802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412803⟩, True.intro⟩, True.intro⟩, step412804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412805 : Forces 13 101 15 [1,6,10,0,9,11,13,8,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412806 : Forces 13 101 15 [1,6,10,14,9,11,13,8,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step412807 : Forces 13 101 15 [1,6,10,0,9,11,13,8,4,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step366308 : Forces 13 101 14 [1,6,10,0,9,11,13,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step412805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366309 : Forces 13 101 14 [1,6,10,0,9,11,0,8,4,13,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step284396 : Forces 13 101 13 [1,6,10,0,9,11,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366307⟩, True.intro⟩, True.intro⟩, step366308⟩, True.intro⟩, True.intro⟩, step366309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195420 : Forces 13 101 12 [1,6,10,0,9,11,0,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284396
  decide +kernel

theorem step366310 : Forces 13 101 14 [1,6,10,0,9,0,11,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step366311 : Forces 13 101 14 [1,6,10,13,9,0,11,8,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step412808 : Forces 13 101 15 [1,6,10,0,9,13,11,8,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412809 : Forces 13 101 15 [1,6,10,14,9,13,11,8,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step412810 : Forces 13 101 15 [1,6,10,0,9,13,11,8,4,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step366312 : Forces 13 101 14 [1,6,10,0,9,13,11,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step412808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366313 : Forces 13 101 14 [1,6,10,0,9,0,11,8,4,13,2,3] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step284397 : Forces 13 101 13 [1,6,10,0,9,0,11,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366311⟩, True.intro⟩, step366312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195421 : Forces 13 101 12 [1,6,10,0,9,0,11,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284397
  decide +kernel

theorem step195422 : Forces 13 101 12 [1,6,10,0,9,0,0,8,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122253 : Forces 13 101 11 [1,6,10,0,9,0,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step195418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195419⟩, True.intro⟩, step195420⟩, step195421⟩, True.intro⟩, True.intro⟩, step195422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195423 : Forces 13 101 12 [1,6,0,10,9,0,0,8,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step195424 : Forces 13 101 12 [1,6,11,10,9,0,0,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step366314 : Forces 13 101 14 [1,6,0,10,9,11,0,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step366315 : Forces 13 101 14 [1,6,13,10,9,11,0,8,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step412811 : Forces 13 101 15 [1,6,0,10,9,11,13,8,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412812 : Forces 13 101 15 [1,6,14,10,9,11,13,8,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step412813 : Forces 13 101 15 [1,6,0,10,9,11,13,8,4,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step366316 : Forces 13 101 14 [1,6,0,10,9,11,13,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step412811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366317 : Forces 13 101 14 [1,6,0,10,9,11,0,8,4,13,2,3] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step284398 : Forces 13 101 13 [1,6,0,10,9,11,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366316⟩, True.intro⟩, True.intro⟩, step366317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195425 : Forces 13 101 12 [1,6,0,10,9,11,0,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284398
  decide +kernel

theorem step195426 : Forces 13 101 12 [1,6,0,10,9,0,11,8,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step195427 : Forces 13 101 12 [1,6,0,10,9,0,0,8,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step122254 : Forces 13 101 11 [1,6,0,10,9,0,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step195423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195424⟩, True.intro⟩, True.intro⟩, step195425⟩, step195426⟩, True.intro⟩, True.intro⟩, step195427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195428 : Forces 13 101 12 [1,6,0,0,9,10,0,8,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step366318 : Forces 13 101 14 [1,6,11,0,9,10,0,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step412814 : Forces 13 101 15 [1,6,11,13,9,10,0,8,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412815 : Forces 13 101 15 [1,6,11,13,9,10,14,8,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step412816 : Forces 13 101 15 [1,6,11,13,9,10,0,8,4,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step366319 : Forces 13 101 14 [1,6,11,13,9,10,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step412814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412815⟩, True.intro⟩, True.intro⟩, step412816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412817 : Forces 13 101 15 [1,6,11,0,9,10,13,8,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412818 : Forces 13 101 15 [1,6,11,14,9,10,13,8,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step412819 : Forces 13 101 15 [1,6,11,0,9,10,13,8,4,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step366320 : Forces 13 101 14 [1,6,11,0,9,10,13,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step412817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366321 : Forces 13 101 14 [1,6,11,0,9,10,0,8,4,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step284399 : Forces 13 101 13 [1,6,11,0,9,10,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366319⟩, True.intro⟩, True.intro⟩, step366320⟩, True.intro⟩, True.intro⟩, step366321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195429 : Forces 13 101 12 [1,6,11,0,9,10,0,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284399
  decide +kernel

theorem step366322 : Forces 13 101 14 [1,6,0,11,9,10,0,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step366323 : Forces 13 101 14 [1,6,13,11,9,10,0,8,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step412820 : Forces 13 101 15 [1,6,0,11,9,10,13,8,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412821 : Forces 13 101 15 [1,6,14,11,9,10,13,8,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step412822 : Forces 13 101 15 [1,6,0,11,9,10,13,8,4,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step366324 : Forces 13 101 14 [1,6,0,11,9,10,13,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step412820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366325 : Forces 13 101 14 [1,6,0,11,9,10,0,8,4,13,2,3] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step284400 : Forces 13 101 13 [1,6,0,11,9,10,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366324⟩, True.intro⟩, True.intro⟩, step366325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195430 : Forces 13 101 12 [1,6,0,11,9,10,0,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284400
  decide +kernel

theorem step195431 : Forces 13 101 12 [1,6,0,0,9,10,11,8,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step195432 : Forces 13 101 12 [1,6,0,0,9,10,0,8,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step122255 : Forces 13 101 11 [1,6,0,0,9,10,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step195428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195429⟩, step195430⟩, True.intro⟩, True.intro⟩, step195431⟩, True.intro⟩, True.intro⟩, step195432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195433 : Forces 13 101 12 [1,6,0,0,9,0,10,8,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step195434 : Forces 13 101 12 [1,6,11,0,9,0,10,8,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step366326 : Forces 13 101 14 [1,6,0,11,9,0,10,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366327 : Forces 13 101 14 [1,6,13,11,9,0,10,8,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step366328 : Forces 13 101 14 [1,6,0,11,9,13,10,8,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step366329 : Forces 13 101 14 [1,6,0,11,9,0,10,8,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step284401 : Forces 13 101 13 [1,6,0,11,9,0,10,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366327⟩, True.intro⟩, True.intro⟩, step366328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195435 : Forces 13 101 12 [1,6,0,11,9,0,10,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284401
  decide +kernel

theorem step366330 : Forces 13 101 14 [1,6,0,0,9,11,10,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step366331 : Forces 13 101 14 [1,6,13,0,9,11,10,8,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step366332 : Forces 13 101 14 [1,6,0,13,9,11,10,8,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step366333 : Forces 13 101 14 [1,6,0,0,9,11,10,8,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step284402 : Forces 13 101 13 [1,6,0,0,9,11,10,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366331⟩, step366332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195436 : Forces 13 101 12 [1,6,0,0,9,11,10,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284402
  decide +kernel

theorem step195437 : Forces 13 101 12 [1,6,0,0,9,0,10,8,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step122256 : Forces 13 101 11 [1,6,0,0,9,0,10,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step195433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195434⟩, step195435⟩, True.intro⟩, step195436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122257 : Forces 13 101 11 [1,6,0,0,9,0,0,8,4,10,2,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step66753 : Forces 13 101 10 [1,6,0,0,9,0,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step122252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122253⟩, step122254⟩, True.intro⟩, step122255⟩, step122256⟩, True.intro⟩, True.intro⟩, step122257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122258 : Forces 13 101 11 [1,6,0,0,0,9,0,8,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step195438 : Forces 13 101 12 [1,6,10,0,0,9,0,8,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step195439 : Forces 13 101 12 [1,6,10,11,0,9,0,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc3c62902946),(2,p 0x739c294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step366334 : Forces 13 101 14 [1,6,10,0,11,9,0,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step412823 : Forces 13 101 15 [1,6,10,13,11,9,0,8,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412824 : Forces 13 101 15 [1,6,10,13,11,9,14,8,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step412825 : Forces 13 101 15 [1,6,10,13,11,9,0,8,4,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step366335 : Forces 13 101 14 [1,6,10,13,11,9,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step412823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412824⟩, True.intro⟩, True.intro⟩, step412825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412826 : Forces 13 101 15 [1,6,10,0,11,9,13,8,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412827 : Forces 13 101 15 [1,6,10,14,11,9,13,8,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step412828 : Forces 13 101 15 [1,6,10,0,11,9,13,8,4,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step366336 : Forces 13 101 14 [1,6,10,0,11,9,13,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step412826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366337 : Forces 13 101 14 [1,6,10,0,11,9,0,8,4,13,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step284403 : Forces 13 101 13 [1,6,10,0,11,9,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366335⟩, True.intro⟩, True.intro⟩, step366336⟩, True.intro⟩, True.intro⟩, step366337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195440 : Forces 13 101 12 [1,6,10,0,11,9,0,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284403
  decide +kernel

theorem step195441 : Forces 13 101 12 [1,6,10,0,0,9,11,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231481e68a41842082102),(2,p 0x162108),(1,p 0x294a)] ?_
  decide +kernel

theorem step195442 : Forces 13 101 12 [1,6,10,0,0,9,0,8,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122259 : Forces 13 101 11 [1,6,10,0,0,9,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step195438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195439⟩, step195440⟩, True.intro⟩, step195441⟩, True.intro⟩, True.intro⟩, step195442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195443 : Forces 13 101 12 [1,6,0,10,0,9,0,8,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step195444 : Forces 13 101 12 [1,6,11,10,0,9,0,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc3c62902946),(2,p 0x739c294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step366338 : Forces 13 101 14 [1,6,0,10,11,9,0,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step366339 : Forces 13 101 14 [1,6,13,10,11,9,0,8,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step366340 : Forces 13 101 14 [1,6,0,10,11,9,13,8,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step366341 : Forces 13 101 14 [1,6,0,10,11,9,0,8,4,13,2,3] [] Required := by
  refine collision 3 6 7 12 30 ?_
  decide +kernel

theorem step284404 : Forces 13 101 13 [1,6,0,10,11,9,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366340⟩, True.intro⟩, True.intro⟩, step366341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195445 : Forces 13 101 12 [1,6,0,10,11,9,0,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284404
  decide +kernel

theorem step195446 : Forces 13 101 12 [1,6,0,10,0,9,11,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231481e31482c418820c2),(2,p 0x529418c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step195447 : Forces 13 101 12 [1,6,0,10,0,9,0,8,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122260 : Forces 13 101 11 [1,6,0,10,0,9,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step195443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195444⟩, True.intro⟩, step195445⟩, True.intro⟩, step195446⟩, True.intro⟩, True.intro⟩, step195447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195448 : Forces 13 101 12 [1,6,0,0,10,9,0,8,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step366342 : Forces 13 101 14 [1,6,11,0,10,9,0,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step412829 : Forces 13 101 15 [1,6,11,13,10,9,0,8,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412830 : Forces 13 101 15 [1,6,11,13,10,9,14,8,4,0,2,3] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step412831 : Forces 13 101 15 [1,6,11,13,10,9,0,8,4,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step366343 : Forces 13 101 14 [1,6,11,13,10,9,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step412829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412830⟩, True.intro⟩, True.intro⟩, step412831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412832 : Forces 13 101 15 [1,6,11,0,10,9,13,8,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412833 : Forces 13 101 15 [1,6,11,14,10,9,13,8,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step412834 : Forces 13 101 15 [1,6,11,0,10,9,13,8,4,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step366344 : Forces 13 101 14 [1,6,11,0,10,9,13,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step412832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366345 : Forces 13 101 14 [1,6,11,0,10,9,0,8,4,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step284405 : Forces 13 101 13 [1,6,11,0,10,9,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366343⟩, True.intro⟩, True.intro⟩, step366344⟩, True.intro⟩, True.intro⟩, step366345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195449 : Forces 13 101 12 [1,6,11,0,10,9,0,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284405
  decide +kernel

theorem step366346 : Forces 13 101 14 [1,6,0,11,10,9,0,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step366347 : Forces 13 101 14 [1,6,13,11,10,9,0,8,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step366348 : Forces 13 101 14 [1,6,0,11,10,9,13,8,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step366349 : Forces 13 101 14 [1,6,0,11,10,9,0,8,4,13,2,3] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step284406 : Forces 13 101 13 [1,6,0,11,10,9,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366348⟩, True.intro⟩, True.intro⟩, step366349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195450 : Forces 13 101 12 [1,6,0,11,10,9,0,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284406
  decide +kernel

theorem step195451 : Forces 13 101 12 [1,6,0,0,10,9,11,8,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step195452 : Forces 13 101 12 [1,6,0,0,10,9,0,8,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step122261 : Forces 13 101 11 [1,6,0,0,10,9,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step195448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195449⟩, step195450⟩, True.intro⟩, True.intro⟩, step195451⟩, True.intro⟩, True.intro⟩, step195452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195453 : Forces 13 101 12 [1,6,0,0,0,9,10,8,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step195454 : Forces 13 101 12 [1,6,11,0,0,9,10,8,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step195455 : Forces 13 101 12 [1,6,0,11,0,9,10,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231481e31482c418820c2),(2,p 0x529418c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step366350 : Forces 13 101 14 [1,6,0,0,11,9,10,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step366351 : Forces 13 101 14 [1,6,13,0,11,9,10,8,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step412835 : Forces 13 101 15 [1,6,0,13,11,9,10,8,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412836 : Forces 13 101 15 [1,6,14,13,11,9,10,8,4,0,2,3] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step412837 : Forces 13 101 15 [1,6,0,13,11,9,10,8,4,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step366352 : Forces 13 101 14 [1,6,0,13,11,9,10,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step412835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366353 : Forces 13 101 14 [1,6,0,0,11,9,10,8,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step284407 : Forces 13 101 13 [1,6,0,0,11,9,10,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366351⟩, step366352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195456 : Forces 13 101 12 [1,6,0,0,11,9,10,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284407
  decide +kernel

theorem step195457 : Forces 13 101 12 [1,6,0,0,0,9,10,8,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step122262 : Forces 13 101 11 [1,6,0,0,0,9,10,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step195453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195454⟩, step195455⟩, step195456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122263 : Forces 13 101 11 [1,6,0,0,0,9,0,8,4,10,2,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step66754 : Forces 13 101 10 [1,6,0,0,0,9,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step122258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122259⟩, step122260⟩, step122261⟩, True.intro⟩, step122262⟩, True.intro⟩, True.intro⟩, step122263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122264 : Forces 13 101 11 [1,6,0,0,0,0,9,8,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step122265 : Forces 13 101 11 [1,6,10,0,0,0,9,8,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step195458 : Forces 13 101 12 [1,6,0,10,0,0,9,8,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step195459 : Forces 13 101 12 [1,6,11,10,0,0,9,8,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step195460 : Forces 13 101 12 [1,6,0,10,11,0,9,8,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step195461 : Forces 13 101 12 [1,6,0,10,0,11,9,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231481e31482c418820c2),(2,p 0x529418c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step195462 : Forces 13 101 12 [1,6,0,10,0,0,9,8,4,11,2,3] [] Required := by
  refine collision 6 8 8 11 17 ?_
  decide +kernel

theorem step122266 : Forces 13 101 11 [1,6,0,10,0,0,9,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step195458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195459⟩, True.intro⟩, step195460⟩, step195461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195463 : Forces 13 101 12 [1,6,0,0,10,0,9,8,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step195464 : Forces 13 101 12 [1,6,11,0,10,0,9,8,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step195465 : Forces 13 101 12 [1,6,0,11,10,0,9,8,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step195466 : Forces 13 101 12 [1,6,0,0,10,11,9,8,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step195467 : Forces 13 101 12 [1,6,0,0,10,0,9,8,4,11,2,3] [] Required := by
  refine collision 6 8 8 11 17 ?_
  decide +kernel

theorem step122267 : Forces 13 101 11 [1,6,0,0,10,0,9,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step195463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195464⟩, step195465⟩, True.intro⟩, step195466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195468 : Forces 13 101 12 [1,6,0,0,0,10,9,8,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step195469 : Forces 13 101 12 [1,6,11,0,0,10,9,8,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step195470 : Forces 13 101 12 [1,6,0,11,0,10,9,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231481e31482c418820c2),(2,p 0x529418c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step195471 : Forces 13 101 12 [1,6,0,0,11,10,9,8,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step195472 : Forces 13 101 12 [1,6,0,0,0,10,9,8,4,11,2,3] [] Required := by
  refine collision 6 8 8 11 17 ?_
  decide +kernel

theorem step122268 : Forces 13 101 11 [1,6,0,0,0,10,9,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step195468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195469⟩, step195470⟩, step195471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122269 : Forces 13 101 11 [1,6,0,0,0,0,9,8,4,10,2,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step66755 : Forces 13 101 10 [1,6,0,0,0,0,9,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step122264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122265⟩, step122266⟩, step122267⟩, step122268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66756 : Forces 13 101 10 [1,6,0,0,0,0,0,8,4,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step31521 : Forces 13 101 9 [1,6,0,0,0,0,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step66750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66751⟩, step66752⟩, step66753⟩, step66754⟩, step66755⟩, True.intro⟩, True.intro⟩, step66756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31522 : Forces 13 101 9 [1,6,0,0,0,0,0,0,4,8,2,3] [] Required := by
  refine priced 1 [(1,p 0x79a59218c6)] ?_
  decide +kernel

theorem step14259 : Forces 13 101 8 [1,0,6,0,0,0,0,0,4,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

end Pure13L101
