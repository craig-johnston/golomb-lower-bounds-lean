import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62629 : Forces 13 101 10 [1,3,0,0,0,5,0,7,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step115456 : Forces 13 101 11 [1,3,9,0,0,5,0,7,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step115457 : Forces 13 101 11 [1,3,9,10,0,5,0,7,0,0,2,6] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step115458 : Forces 13 101 11 [1,3,9,0,10,5,0,7,0,0,2,6] [] Required := by
  refine priced 10000 [(645,p 0x1964c4a0992730839468c41862083102),(323,p 0xca64a504473982908),(1290,p 0xba64a504473982108),(323,p 0x5c94a42108)] ?_
  decide +kernel

theorem step115459 : Forces 13 101 11 [1,3,9,0,0,5,10,7,0,0,2,6] [] Required := by
  refine priced 11 [(1,p 0xca64a5025271a58841842082102),(2,p 0x65325281a2908),(2,p 0x5532528162108)] ?_
  decide +kernel

theorem step183324 : Forces 13 101 12 [1,3,9,0,0,5,0,7,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step183325 : Forces 13 101 12 [1,3,9,11,0,5,0,7,10,0,2,6] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(1379,p 0xc96a49120e61a2948),(1379,p 0x739c294a)] ?_
  decide +kernel

theorem step183326 : Forces 13 101 12 [1,3,9,0,11,5,0,7,10,0,2,6] [] Required := by
  refine priced 9998 [(588,p 0xc98a48c520992730939478c41862083102),(1765,p 0x5a943c73982108),(588,p 0x16a50739c2108)] ?_
  decide +kernel

theorem step183327 : Forces 13 101 12 [1,3,9,0,0,5,11,7,10,0,2,6] [] Required := by
  refine priced 2 [(1,p 0x2d4a1a2108)] ?_
  decide +kernel

theorem step183328 : Forces 13 101 12 [1,3,9,0,0,5,0,7,10,11,2,6] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step115460 : Forces 13 101 11 [1,3,9,0,0,5,0,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step183324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183325⟩, step183326⟩, True.intro⟩, step183327⟩, True.intro⟩, True.intro⟩, step183328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115461 : Forces 13 101 11 [1,3,9,0,0,5,0,7,0,10,2,6] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step62630 : Forces 13 101 10 [1,3,9,0,0,5,0,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step115456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115457⟩, step115458⟩, True.intro⟩, step115459⟩, True.intro⟩, step115460⟩, step115461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115462 : Forces 13 101 11 [1,3,0,9,0,5,0,7,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115463 : Forces 13 101 11 [1,3,10,9,0,5,0,7,0,0,2,6] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step183329 : Forces 13 101 12 [1,3,0,9,10,5,0,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step183330 : Forces 13 101 12 [1,3,11,9,10,5,0,7,0,0,2,6] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step271051 : Forces 13 101 13 [1,3,0,9,10,5,11,7,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271052 : Forces 13 101 13 [1,3,12,9,10,5,11,7,0,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step271053 : Forces 13 101 13 [1,3,0,9,10,5,11,7,12,0,2,6] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step359337 : Forces 13 101 14 [1,3,0,9,10,5,11,7,0,12,2,6] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step359338 : Forces 13 101 14 [1,3,13,9,10,5,11,7,0,12,2,6] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step359339 : Forces 13 101 14 [1,3,0,9,10,5,11,7,13,12,2,6] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step271054 : Forces 13 101 13 [1,3,0,9,10,5,11,7,0,12,2,6] [] Required := by
  refine splitGap ?_ step359337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183331 : Forces 13 101 12 [1,3,0,9,10,5,11,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step271051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271053⟩, step271054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271055 : Forces 13 101 13 [1,3,0,9,10,5,0,7,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step271056 : Forces 13 101 13 [1,3,12,9,10,5,0,7,11,0,2,6] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step271057 : Forces 13 101 13 [1,3,0,9,10,5,12,7,11,0,2,6] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step359340 : Forces 13 101 14 [1,3,0,9,10,5,0,7,11,12,2,6] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step359341 : Forces 13 101 14 [1,3,13,9,10,5,0,7,11,12,2,6] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step359342 : Forces 13 101 14 [1,3,0,9,10,5,13,7,11,12,2,6] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step271058 : Forces 13 101 13 [1,3,0,9,10,5,0,7,11,12,2,6] [] Required := by
  refine splitGap ?_ step359340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183332 : Forces 13 101 12 [1,3,0,9,10,5,0,7,11,0,2,6] [] Required := by
  refine splitGap ?_ step271055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271057⟩, True.intro⟩, True.intro⟩, step271058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183333 : Forces 13 101 12 [1,3,0,9,10,5,0,7,0,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step115464 : Forces 13 101 11 [1,3,0,9,10,5,0,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step183329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183331⟩, True.intro⟩, step183332⟩, step183333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183334 : Forces 13 101 12 [1,3,0,9,0,5,10,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step183335 : Forces 13 101 12 [1,3,11,9,0,5,10,7,0,0,2,6] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step271059 : Forces 13 101 13 [1,3,0,9,11,5,10,7,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271060 : Forces 13 101 13 [1,3,12,9,11,5,10,7,0,0,2,6] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step271061 : Forces 13 101 13 [1,3,0,9,11,5,10,7,12,0,2,6] [] Required := by
  refine priced 12 [(1,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step271062 : Forces 13 101 13 [1,3,0,9,11,5,10,7,0,12,2,6] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step183336 : Forces 13 101 12 [1,3,0,9,11,5,10,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step271059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271061⟩, step271062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271063 : Forces 13 101 13 [1,3,0,9,0,5,10,7,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271064 : Forces 13 101 13 [1,3,12,9,0,5,10,7,11,0,2,6] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step271065 : Forces 13 101 13 [1,3,0,9,12,5,10,7,11,0,2,6] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step271066 : Forces 13 101 13 [1,3,0,9,0,5,10,7,11,12,2,6] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step183337 : Forces 13 101 12 [1,3,0,9,0,5,10,7,11,0,2,6] [] Required := by
  refine splitGap ?_ step271063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271064⟩, True.intro⟩, step271065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271067 : Forces 13 101 13 [1,3,0,9,0,5,10,7,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step271068 : Forces 13 101 13 [1,3,12,9,0,5,10,7,0,11,2,6] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step271069 : Forces 13 101 13 [1,3,0,9,12,5,10,7,0,11,2,6] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step271070 : Forces 13 101 13 [1,3,0,9,0,5,10,7,12,11,2,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step183338 : Forces 13 101 12 [1,3,0,9,0,5,10,7,0,11,2,6] [] Required := by
  refine splitGap ?_ step271067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271068⟩, True.intro⟩, step271069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115465 : Forces 13 101 11 [1,3,0,9,0,5,10,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step183334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183335⟩, True.intro⟩, step183336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183337⟩, step183338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183339 : Forces 13 101 12 [1,3,0,9,0,5,0,7,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step183340 : Forces 13 101 12 [1,3,11,9,0,5,0,7,10,0,2,6] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(1379,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step271071 : Forces 13 101 13 [1,3,0,9,11,5,0,7,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step271072 : Forces 13 101 13 [1,3,12,9,11,5,0,7,10,0,2,6] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step271073 : Forces 13 101 13 [1,3,0,9,11,5,12,7,10,0,2,6] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step271074 : Forces 13 101 13 [1,3,0,9,11,5,0,7,10,12,2,6] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step183341 : Forces 13 101 12 [1,3,0,9,11,5,0,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step271071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271073⟩, True.intro⟩, True.intro⟩, step271074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271075 : Forces 13 101 13 [1,3,0,9,0,5,11,7,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271076 : Forces 13 101 13 [1,3,12,9,0,5,11,7,10,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step271077 : Forces 13 101 13 [1,3,0,9,12,5,11,7,10,0,2,6] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step271078 : Forces 13 101 13 [1,3,0,9,0,5,11,7,10,12,2,6] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step183342 : Forces 13 101 12 [1,3,0,9,0,5,11,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step271075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271076⟩, True.intro⟩, step271077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183343 : Forces 13 101 12 [1,3,0,9,0,5,0,7,10,11,2,6] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step115466 : Forces 13 101 11 [1,3,0,9,0,5,0,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step183339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183340⟩, True.intro⟩, step183341⟩, True.intro⟩, step183342⟩, True.intro⟩, True.intro⟩, step183343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183344 : Forces 13 101 12 [1,3,0,9,0,5,0,7,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step183345 : Forces 13 101 12 [1,3,11,9,0,5,0,7,0,10,2,6] [] Required := by
  refine priced 25 [(1,p 0x192d282641cc3462902946),(1,p 0xb94941120e61a3148),(4,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step359343 : Forces 13 101 14 [1,3,0,9,11,5,0,7,0,10,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359344 : Forces 13 101 14 [1,3,13,9,11,5,0,7,0,10,2,6] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step359345 : Forces 13 101 14 [1,3,0,9,11,5,13,7,0,10,2,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step359346 : Forces 13 101 14 [1,3,0,9,11,5,0,7,13,10,2,6] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step271079 : Forces 13 101 13 [1,3,0,9,11,5,0,7,0,10,2,6] [] Required := by
  refine splitGap ?_ step359343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359345⟩, True.intro⟩, step359346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183346 : Forces 13 101 12 [1,3,0,9,11,5,0,7,0,10,2,6] [] Required := by
  refine advance 9 11 ?_ step271079
  decide +kernel

theorem step183347 : Forces 13 101 12 [1,3,0,9,0,5,11,7,0,10,2,6] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step183348 : Forces 13 101 12 [1,3,0,9,0,5,0,7,11,10,2,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step115467 : Forces 13 101 11 [1,3,0,9,0,5,0,7,0,10,2,6] [] Required := by
  refine splitGap ?_ step183344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183345⟩, True.intro⟩, step183346⟩, True.intro⟩, step183347⟩, True.intro⟩, step183348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62631 : Forces 13 101 10 [1,3,0,9,0,5,0,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step115462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115463⟩, True.intro⟩, step115464⟩, True.intro⟩, step115465⟩, True.intro⟩, step115466⟩, step115467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115468 : Forces 13 101 11 [1,3,0,0,9,5,0,7,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step115469 : Forces 13 101 11 [1,3,10,0,9,5,0,7,0,0,2,6] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step183349 : Forces 13 101 12 [1,3,0,10,9,5,0,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step183350 : Forces 13 101 12 [1,3,11,10,9,5,0,7,0,0,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step271080 : Forces 13 101 13 [1,3,0,10,9,5,11,7,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271081 : Forces 13 101 13 [1,3,12,10,9,5,11,7,0,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step271082 : Forces 13 101 13 [1,3,0,10,9,5,11,7,12,0,2,6] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step271083 : Forces 13 101 13 [1,3,0,10,9,5,11,7,0,12,2,6] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step183351 : Forces 13 101 12 [1,3,0,10,9,5,11,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step271080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271082⟩, step271083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271084 : Forces 13 101 13 [1,3,0,10,9,5,0,7,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step271085 : Forces 13 101 13 [1,3,12,10,9,5,0,7,11,0,2,6] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step271086 : Forces 13 101 13 [1,3,0,10,9,5,12,7,11,0,2,6] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step271087 : Forces 13 101 13 [1,3,0,10,9,5,0,7,11,12,2,6] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step183352 : Forces 13 101 12 [1,3,0,10,9,5,0,7,11,0,2,6] [] Required := by
  refine splitGap ?_ step271084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271086⟩, True.intro⟩, True.intro⟩, step271087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183353 : Forces 13 101 12 [1,3,0,10,9,5,0,7,0,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step115470 : Forces 13 101 11 [1,3,0,10,9,5,0,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step183349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183351⟩, True.intro⟩, step183352⟩, step183353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183354 : Forces 13 101 12 [1,3,0,0,9,5,10,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step183355 : Forces 13 101 12 [1,3,11,0,9,5,10,7,0,0,2,6] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step183356 : Forces 13 101 12 [1,3,0,11,9,5,10,7,0,0,2,6] [] Required := by
  refine priced 33 [(2,p 0x65931281693894984a4a34618830c2),(3,p 0xca64a501c318818c2),(1,p 0x2e4a52)] ?_
  decide +kernel

theorem step271088 : Forces 13 101 13 [1,3,0,0,9,5,10,7,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step271089 : Forces 13 101 13 [1,3,12,0,9,5,10,7,11,0,2,6] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step271090 : Forces 13 101 13 [1,3,0,12,9,5,10,7,11,0,2,6] [] Required := by
  refine priced 12 [(1,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step271091 : Forces 13 101 13 [1,3,0,0,9,5,10,7,11,12,2,6] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step183357 : Forces 13 101 12 [1,3,0,0,9,5,10,7,11,0,2,6] [] Required := by
  refine splitGap ?_ step271088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271089⟩, step271090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183358 : Forces 13 101 12 [1,3,0,0,9,5,10,7,0,11,2,6] [] Required := by
  refine priced 9 [(1,p 0xb92940d1c318818c2),(2,p 0x992940b1c318818c2),(1,p 0x94a42908)] ?_
  decide +kernel

theorem step115471 : Forces 13 101 11 [1,3,0,0,9,5,10,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step183354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183355⟩, step183356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183357⟩, step183358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183359 : Forces 13 101 12 [1,3,0,0,9,5,0,7,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step183360 : Forces 13 101 12 [1,3,11,0,9,5,0,7,10,0,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step271092 : Forces 13 101 13 [1,3,0,11,9,5,0,7,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step271093 : Forces 13 101 13 [1,3,12,11,9,5,0,7,10,0,2,6] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step271094 : Forces 13 101 13 [1,3,0,11,9,5,12,7,10,0,2,6] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step271095 : Forces 13 101 13 [1,3,0,11,9,5,0,7,10,12,2,6] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step183361 : Forces 13 101 12 [1,3,0,11,9,5,0,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step271092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271094⟩, True.intro⟩, True.intro⟩, step271095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271096 : Forces 13 101 13 [1,3,0,0,9,5,11,7,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step271097 : Forces 13 101 13 [1,3,12,0,9,5,11,7,10,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step271098 : Forces 13 101 13 [1,3,0,12,9,5,11,7,10,0,2,6] [] Required := by
  refine priced 12 [(1,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step271099 : Forces 13 101 13 [1,3,0,0,9,5,11,7,10,12,2,6] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step183362 : Forces 13 101 12 [1,3,0,0,9,5,11,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step271096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271097⟩, step271098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183363 : Forces 13 101 12 [1,3,0,0,9,5,0,7,10,11,2,6] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step115472 : Forces 13 101 11 [1,3,0,0,9,5,0,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step183359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183360⟩, step183361⟩, True.intro⟩, True.intro⟩, step183362⟩, True.intro⟩, True.intro⟩, step183363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183364 : Forces 13 101 12 [1,3,0,0,9,5,0,7,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step183365 : Forces 13 101 12 [1,3,11,0,9,5,0,7,0,10,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step359347 : Forces 13 101 14 [1,3,0,11,9,5,0,7,0,10,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359348 : Forces 13 101 14 [1,3,13,11,9,5,0,7,0,10,2,6] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step359349 : Forces 13 101 14 [1,3,0,11,9,5,13,7,0,10,2,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step359350 : Forces 13 101 14 [1,3,0,11,9,5,0,7,13,10,2,6] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step271100 : Forces 13 101 13 [1,3,0,11,9,5,0,7,0,10,2,6] [] Required := by
  refine splitGap ?_ step359347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359349⟩, True.intro⟩, step359350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183366 : Forces 13 101 12 [1,3,0,11,9,5,0,7,0,10,2,6] [] Required := by
  refine advance 9 11 ?_ step271100
  decide +kernel

theorem step183367 : Forces 13 101 12 [1,3,0,0,9,5,11,7,0,10,2,6] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step183368 : Forces 13 101 12 [1,3,0,0,9,5,0,7,11,10,2,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step115473 : Forces 13 101 11 [1,3,0,0,9,5,0,7,0,10,2,6] [] Required := by
  refine splitGap ?_ step183364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183365⟩, step183366⟩, True.intro⟩, True.intro⟩, step183367⟩, True.intro⟩, step183368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62632 : Forces 13 101 10 [1,3,0,0,9,5,0,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step115468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115469⟩, step115470⟩, True.intro⟩, True.intro⟩, step115471⟩, True.intro⟩, step115472⟩, step115473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115474 : Forces 13 101 11 [1,3,0,0,0,5,9,7,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step115475 : Forces 13 101 11 [1,3,10,0,0,5,9,7,0,0,2,6] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step183369 : Forces 13 101 12 [1,3,0,10,0,5,9,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step183370 : Forces 13 101 12 [1,3,11,10,0,5,9,7,0,0,2,6] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step183371 : Forces 13 101 12 [1,3,0,10,11,5,9,7,0,0,2,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step271101 : Forces 13 101 13 [1,3,0,10,0,5,9,7,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271102 : Forces 13 101 13 [1,3,12,10,0,5,9,7,11,0,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step271103 : Forces 13 101 13 [1,3,0,10,12,5,9,7,11,0,2,6] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step271104 : Forces 13 101 13 [1,3,0,10,0,5,9,7,11,12,2,6] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step183372 : Forces 13 101 12 [1,3,0,10,0,5,9,7,11,0,2,6] [] Required := by
  refine splitGap ?_ step271101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271102⟩, True.intro⟩, step271103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271105 : Forces 13 101 13 [1,3,0,10,0,5,9,7,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step271106 : Forces 13 101 13 [1,3,12,10,0,5,9,7,0,11,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step434456 : Forces 13 101 16 [1,3,0,10,12,5,9,7,0,11,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434457 : Forces 13 101 16 [1,3,15,10,12,5,9,7,0,11,2,6] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step434458 : Forces 13 101 16 [1,3,0,10,12,5,9,7,15,11,2,6] [] Required := by
  refine collision 4 7 8 10 26 ?_
  decide +kernel

theorem step409277 : Forces 13 101 15 [1,3,0,10,12,5,9,7,0,11,2,6] [] Required := by
  refine splitGap ?_ step434456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359351 : Forces 13 101 14 [1,3,0,10,12,5,9,7,0,11,2,6] [] Required := by
  refine advance 5 7 ?_ step409277
  decide +kernel

theorem step271107 : Forces 13 101 13 [1,3,0,10,12,5,9,7,0,11,2,6] [] Required := by
  refine advance 9 11 ?_ step359351
  decide +kernel

theorem step271108 : Forces 13 101 13 [1,3,0,10,0,5,9,7,12,11,2,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step183373 : Forces 13 101 12 [1,3,0,10,0,5,9,7,0,11,2,6] [] Required := by
  refine splitGap ?_ step271105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271106⟩, True.intro⟩, step271107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115476 : Forces 13 101 11 [1,3,0,10,0,5,9,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step183369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183370⟩, True.intro⟩, step183371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183372⟩, step183373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115477 : Forces 13 101 11 [1,3,0,0,10,5,9,7,0,0,2,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step183374 : Forces 13 101 12 [1,3,0,0,0,5,9,7,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step183375 : Forces 13 101 12 [1,3,11,0,0,5,9,7,10,0,2,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step271109 : Forces 13 101 13 [1,3,0,11,0,5,9,7,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271110 : Forces 13 101 13 [1,3,12,11,0,5,9,7,10,0,2,6] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step271111 : Forces 13 101 13 [1,3,0,11,12,5,9,7,10,0,2,6] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step271112 : Forces 13 101 13 [1,3,0,11,0,5,9,7,10,12,2,6] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step183376 : Forces 13 101 12 [1,3,0,11,0,5,9,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step271109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271110⟩, True.intro⟩, step271111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183377 : Forces 13 101 12 [1,3,0,0,11,5,9,7,10,0,2,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step183378 : Forces 13 101 12 [1,3,0,0,0,5,9,7,10,11,2,6] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step115478 : Forces 13 101 11 [1,3,0,0,0,5,9,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step183374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183375⟩, step183376⟩, step183377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115479 : Forces 13 101 11 [1,3,0,0,0,5,9,7,0,10,2,6] [] Required := by
  refine priced 10003 [(667,p 0xc96940949c4a4c44d24418820c2),(2000,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step62633 : Forces 13 101 10 [1,3,0,0,0,5,9,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step115474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115475⟩, step115476⟩, step115477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115478⟩, step115479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115480 : Forces 13 101 11 [1,3,0,0,0,5,0,7,9,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step183379 : Forces 13 101 12 [1,3,10,0,0,5,0,7,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step271113 : Forces 13 101 13 [1,3,10,11,0,5,0,7,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step271114 : Forces 13 101 13 [1,3,10,11,12,5,0,7,9,0,2,6] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step271115 : Forces 13 101 13 [1,3,10,11,0,5,12,7,9,0,2,6] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step271116 : Forces 13 101 13 [1,3,10,11,0,5,0,7,9,12,2,6] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step183380 : Forces 13 101 12 [1,3,10,11,0,5,0,7,9,0,2,6] [] Required := by
  refine splitGap ?_ step271113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271114⟩, True.intro⟩, step271115⟩, True.intro⟩, True.intro⟩, step271116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183381 : Forces 13 101 12 [1,3,10,0,11,5,0,7,9,0,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step183382 : Forces 13 101 12 [1,3,10,0,0,5,11,7,9,0,2,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step183383 : Forces 13 101 12 [1,3,10,0,0,5,0,7,9,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step115481 : Forces 13 101 11 [1,3,10,0,0,5,0,7,9,0,2,6] [] Required := by
  refine splitGap ?_ step183379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183380⟩, step183381⟩, True.intro⟩, step183382⟩, True.intro⟩, True.intro⟩, step183383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183384 : Forces 13 101 12 [1,3,0,10,0,5,0,7,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step271117 : Forces 13 101 13 [1,3,11,10,0,5,0,7,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step271118 : Forces 13 101 13 [1,3,11,10,12,5,0,7,9,0,2,6] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step271119 : Forces 13 101 13 [1,3,11,10,0,5,12,7,9,0,2,6] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step271120 : Forces 13 101 13 [1,3,11,10,0,5,0,7,9,12,2,6] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step183385 : Forces 13 101 12 [1,3,11,10,0,5,0,7,9,0,2,6] [] Required := by
  refine splitGap ?_ step271117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271118⟩, True.intro⟩, step271119⟩, True.intro⟩, True.intro⟩, step271120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183386 : Forces 13 101 12 [1,3,0,10,11,5,0,7,9,0,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step183387 : Forces 13 101 12 [1,3,0,10,0,5,11,7,9,0,2,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step183388 : Forces 13 101 12 [1,3,0,10,0,5,0,7,9,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115482 : Forces 13 101 11 [1,3,0,10,0,5,0,7,9,0,2,6] [] Required := by
  refine splitGap ?_ step183384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183385⟩, True.intro⟩, step183386⟩, True.intro⟩, step183387⟩, True.intro⟩, True.intro⟩, step183388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183389 : Forces 13 101 12 [1,3,0,0,10,5,0,7,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step183390 : Forces 13 101 12 [1,3,11,0,10,5,0,7,9,0,2,6] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step271121 : Forces 13 101 13 [1,3,0,11,10,5,0,7,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step271122 : Forces 13 101 13 [1,3,12,11,10,5,0,7,9,0,2,6] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step271123 : Forces 13 101 13 [1,3,0,11,10,5,12,7,9,0,2,6] [] Required := by
  refine priced 12 [(1,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step271124 : Forces 13 101 13 [1,3,0,11,10,5,0,7,9,12,2,6] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step183391 : Forces 13 101 12 [1,3,0,11,10,5,0,7,9,0,2,6] [] Required := by
  refine splitGap ?_ step271121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271123⟩, True.intro⟩, True.intro⟩, step271124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183392 : Forces 13 101 12 [1,3,0,0,10,5,11,7,9,0,2,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step183393 : Forces 13 101 12 [1,3,0,0,10,5,0,7,9,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step115483 : Forces 13 101 11 [1,3,0,0,10,5,0,7,9,0,2,6] [] Required := by
  refine splitGap ?_ step183389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183390⟩, step183391⟩, True.intro⟩, True.intro⟩, step183392⟩, True.intro⟩, True.intro⟩, step183393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183394 : Forces 13 101 12 [1,3,0,0,0,5,10,7,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step183395 : Forces 13 101 12 [1,3,11,0,0,5,10,7,9,0,2,6] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step271125 : Forces 13 101 13 [1,3,0,11,0,5,10,7,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271126 : Forces 13 101 13 [1,3,12,11,0,5,10,7,9,0,2,6] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step271127 : Forces 13 101 13 [1,3,0,11,12,5,10,7,9,0,2,6] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step271128 : Forces 13 101 13 [1,3,0,11,0,5,10,7,9,12,2,6] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step183396 : Forces 13 101 12 [1,3,0,11,0,5,10,7,9,0,2,6] [] Required := by
  refine splitGap ?_ step271125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271126⟩, True.intro⟩, step271127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183397 : Forces 13 101 12 [1,3,0,0,11,5,10,7,9,0,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step183398 : Forces 13 101 12 [1,3,0,0,0,5,10,7,9,11,2,6] [] Required := by
  refine collision 5 8 8 11 22 ?_
  decide +kernel

theorem step115484 : Forces 13 101 11 [1,3,0,0,0,5,10,7,9,0,2,6] [] Required := by
  refine splitGap ?_ step183394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183395⟩, step183396⟩, step183397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115485 : Forces 13 101 11 [1,3,0,0,0,5,0,7,9,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62634 : Forces 13 101 10 [1,3,0,0,0,5,0,7,9,0,2,6] [] Required := by
  refine splitGap ?_ step115480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115481⟩, step115482⟩, step115483⟩, True.intro⟩, step115484⟩, True.intro⟩, True.intro⟩, step115485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115486 : Forces 13 101 11 [1,3,0,0,0,5,0,7,0,9,2,6] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step115487 : Forces 13 101 11 [1,3,10,0,0,5,0,7,0,9,2,6] [] Required := by
  refine priced 10 [(1,p 0xb92941120e61a68841842082102),(1,p 0x2e4a504473986922106),(2,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step271129 : Forces 13 101 13 [1,3,0,10,0,5,0,7,0,9,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step271130 : Forces 13 101 13 [1,3,12,10,0,5,0,7,0,9,2,6] [] Required := by
  refine priced 10001 [(1667,p 0xb94941120e61a3148),(833,p 0x992941120e61a3148)] ?_
  decide +kernel

theorem step271131 : Forces 13 101 13 [1,3,0,10,12,5,0,7,0,9,2,6] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step271132 : Forces 13 101 13 [1,3,0,10,0,5,12,7,0,9,2,6] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step271133 : Forces 13 101 13 [1,3,0,10,0,5,0,7,12,9,2,6] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step183399 : Forces 13 101 12 [1,3,0,10,0,5,0,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step271129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271130⟩, True.intro⟩, step271131⟩, True.intro⟩, step271132⟩, True.intro⟩, step271133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115488 : Forces 13 101 11 [1,3,0,10,0,5,0,7,0,9,2,6] [] Required := by
  refine advance 9 11 ?_ step183399
  decide +kernel

theorem step271134 : Forces 13 101 13 [1,3,0,0,10,5,0,7,0,9,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step271135 : Forces 13 101 13 [1,3,12,0,10,5,0,7,0,9,2,6] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step359352 : Forces 13 101 14 [1,3,0,12,10,5,0,7,0,9,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359353 : Forces 13 101 14 [1,3,13,12,10,5,0,7,0,9,2,6] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step409278 : Forces 13 101 15 [1,3,0,12,10,5,13,7,0,9,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409279 : Forces 13 101 15 [1,3,14,12,10,5,13,7,0,9,2,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409280 : Forces 13 101 15 [1,3,0,12,10,5,13,7,14,9,2,6] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step359354 : Forces 13 101 14 [1,3,0,12,10,5,13,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step409278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359355 : Forces 13 101 14 [1,3,0,12,10,5,0,7,13,9,2,6] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step271136 : Forces 13 101 13 [1,3,0,12,10,5,0,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step359352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359354⟩, True.intro⟩, step359355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271137 : Forces 13 101 13 [1,3,0,0,10,5,12,7,0,9,2,6] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step271138 : Forces 13 101 13 [1,3,0,0,10,5,0,7,12,9,2,6] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step183400 : Forces 13 101 12 [1,3,0,0,10,5,0,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step271134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271135⟩, step271136⟩, True.intro⟩, True.intro⟩, step271137⟩, True.intro⟩, step271138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115489 : Forces 13 101 11 [1,3,0,0,10,5,0,7,0,9,2,6] [] Required := by
  refine advance 9 11 ?_ step183400
  decide +kernel

theorem step115490 : Forces 13 101 11 [1,3,0,0,0,5,10,7,0,9,2,6] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step115491 : Forces 13 101 11 [1,3,0,0,0,5,0,7,10,9,2,6] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step62635 : Forces 13 101 10 [1,3,0,0,0,5,0,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step115486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115487⟩, step115488⟩, step115489⟩, True.intro⟩, step115490⟩, True.intro⟩, step115491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29436 : Forces 13 101 9 [1,3,0,0,0,5,0,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step62629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62630⟩, step62631⟩, step62632⟩, True.intro⟩, step62633⟩, True.intro⟩, step62634⟩, step62635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13529 : Forces 13 101 8 [1,3,0,0,0,5,0,7,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29436
  decide +kernel

end Pure13L101
