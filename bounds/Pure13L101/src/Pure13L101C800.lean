import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31870 : Forces 13 101 9 [1,3,0,5,0,7,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step31871 : Forces 13 101 9 [1,3,8,5,0,7,0,0,0,6,0,2] [] Required := by
  refine priced 10000 [(588,p 0x64c5a8caaa92730f18a40c51852882942),(294,p 0xc98b5154d11ce61a2948),(1177,p 0xc98b5134d11ce61a2948),(294,p 0x62d64d3447398294a)] ?_
  decide +kernel

theorem step67644 : Forces 13 101 10 [1,3,0,5,8,7,0,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step67645 : Forces 13 101 10 [1,3,9,5,8,7,0,0,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step123683 : Forces 13 101 11 [1,3,0,5,8,7,9,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step123684 : Forces 13 101 11 [1,3,10,5,8,7,9,0,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step123685 : Forces 13 101 11 [1,3,0,5,8,7,9,10,0,6,0,2] [] Required := by
  refine priced 33 [(2,p 0x64c5a8c98940a49c4a4c34618830c2),(1,p 0x64c5a8c98940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step123686 : Forces 13 101 11 [1,3,0,5,8,7,9,0,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step123687 : Forces 13 101 11 [1,3,0,5,8,7,9,0,0,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step67646 : Forces 13 101 10 [1,3,0,5,8,7,9,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step123683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123685⟩, step123686⟩, True.intro⟩, step123687⟩, True.intro⟩
  decide +kernel

theorem step123688 : Forces 13 101 11 [1,3,0,5,8,7,0,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123689 : Forces 13 101 11 [1,3,10,5,8,7,0,9,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step123690 : Forces 13 101 11 [1,3,0,5,8,7,10,9,0,6,0,2] [] Required := by
  refine priced 33 [(2,p 0x64c5a8c98940a49c4a4c34618830c2),(1,p 0x64c5a8c98940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step123691 : Forces 13 101 11 [1,3,0,5,8,7,0,9,10,6,0,2] [] Required := by
  refine priced 9997 [(625,p 0x19316a18b48c5a0a94730939441c834618830c2),(208,p 0x19316a18b48c5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step197384 : Forces 13 101 12 [1,3,0,5,8,7,0,9,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step197385 : Forces 13 101 12 [1,3,11,5,8,7,0,9,0,6,10,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197386 : Forces 13 101 12 [1,3,0,5,8,7,11,9,0,6,10,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step197387 : Forces 13 101 12 [1,3,0,5,8,7,0,9,11,6,10,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step123692 : Forces 13 101 11 [1,3,0,5,8,7,0,9,0,6,10,2] [] Required := by
  refine splitGap ?_ step197384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197386⟩, True.intro⟩, step197387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67647 : Forces 13 101 10 [1,3,0,5,8,7,0,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step123688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123690⟩, True.intro⟩, step123691⟩, True.intro⟩, step123692⟩, True.intro⟩
  decide +kernel

theorem step67648 : Forces 13 101 10 [1,3,0,5,8,7,0,0,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step67649 : Forces 13 101 10 [1,3,0,5,8,7,0,0,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step31872 : Forces 13 101 9 [1,3,0,5,8,7,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step67644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67646⟩, step67647⟩, step67648⟩, True.intro⟩, step67649⟩, True.intro⟩
  decide +kernel

theorem step67650 : Forces 13 101 10 [1,3,0,5,0,7,8,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step67651 : Forces 13 101 10 [1,3,9,5,0,7,8,0,0,6,0,2] [] Required := by
  refine priced 10000 [(333,p 0x3262d4655290712830f1ca40c51852882942),(334,p 0x64c5a8caa4a0e21061e3148),(333,p 0x64c5a8ca64a0e21061e3148),(333,p 0x64c5a8aa64a0e21061a3148),(667,p 0x3262d44d321071a2948)] ?_
  decide +kernel

theorem step123693 : Forces 13 101 11 [1,3,0,5,9,7,8,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step123694 : Forces 13 101 11 [1,3,10,5,9,7,8,0,0,6,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step197388 : Forces 13 101 12 [1,3,0,5,9,7,8,10,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step197389 : Forces 13 101 12 [1,3,11,5,9,7,8,10,0,6,0,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step197390 : Forces 13 101 12 [1,3,0,5,9,7,8,10,11,6,0,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step286834 : Forces 13 101 13 [1,3,0,5,9,7,8,10,0,6,11,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step286835 : Forces 13 101 13 [1,3,12,5,9,7,8,10,0,6,11,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step286836 : Forces 13 101 13 [1,3,0,5,9,7,8,10,12,6,11,2] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step197391 : Forces 13 101 12 [1,3,0,5,9,7,8,10,0,6,11,2] [] Required := by
  refine splitGap ?_ step286834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123695 : Forces 13 101 11 [1,3,0,5,9,7,8,10,0,6,0,2] [] Required := by
  refine splitGap ?_ step197388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197390⟩, True.intro⟩, step197391⟩, True.intro⟩
  decide +kernel

theorem step123696 : Forces 13 101 11 [1,3,0,5,9,7,8,0,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step123697 : Forces 13 101 11 [1,3,0,5,9,7,8,0,0,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step67652 : Forces 13 101 10 [1,3,0,5,9,7,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step123693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123695⟩, step123696⟩, True.intro⟩, step123697⟩, True.intro⟩
  decide +kernel

theorem step123698 : Forces 13 101 11 [1,3,0,5,0,7,8,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step123699 : Forces 13 101 11 [1,3,10,5,0,7,8,9,0,6,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step123700 : Forces 13 101 11 [1,3,0,5,10,7,8,9,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step123701 : Forces 13 101 11 [1,3,0,5,0,7,8,9,10,6,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step197392 : Forces 13 101 12 [1,3,0,5,0,7,8,9,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step197393 : Forces 13 101 12 [1,3,11,5,0,7,8,9,0,6,10,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197394 : Forces 13 101 12 [1,3,0,5,11,7,8,9,0,6,10,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step197395 : Forces 13 101 12 [1,3,0,5,0,7,8,9,11,6,10,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step123702 : Forces 13 101 11 [1,3,0,5,0,7,8,9,0,6,10,2] [] Required := by
  refine splitGap ?_ step197392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197393⟩, True.intro⟩, step197394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67653 : Forces 13 101 10 [1,3,0,5,0,7,8,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step123698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123699⟩, True.intro⟩, step123700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123701⟩, True.intro⟩, step123702⟩, True.intro⟩
  decide +kernel

theorem step67654 : Forces 13 101 10 [1,3,0,5,0,7,8,0,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step67655 : Forces 13 101 10 [1,3,0,5,0,7,8,0,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step31873 : Forces 13 101 9 [1,3,0,5,0,7,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step67650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67651⟩, True.intro⟩, step67652⟩, True.intro⟩, True.intro⟩, step67653⟩, step67654⟩, True.intro⟩, step67655⟩, True.intro⟩
  decide +kernel

theorem step67656 : Forces 13 101 10 [1,3,0,5,0,7,0,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67657 : Forces 13 101 10 [1,3,9,5,0,7,0,8,0,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0a9473111ca40c51862883142),(357,p 0x64c5a8a94941320e61a2948),(1429,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step123703 : Forces 13 101 11 [1,3,0,5,9,7,0,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123704 : Forces 13 101 11 [1,3,10,5,9,7,0,8,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step123705 : Forces 13 101 11 [1,3,0,5,9,7,10,8,0,6,0,2] [] Required := by
  refine priced 33 [(2,p 0x64c5a8c98940a49c4a4c34618830c2),(1,p 0x64c5a8c98940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step123706 : Forces 13 101 11 [1,3,0,5,9,7,0,8,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step123707 : Forces 13 101 11 [1,3,0,5,9,7,0,8,0,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step67658 : Forces 13 101 10 [1,3,0,5,9,7,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step123703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123705⟩, True.intro⟩, step123706⟩, True.intro⟩, step123707⟩, True.intro⟩
  decide +kernel

theorem step123708 : Forces 13 101 11 [1,3,0,5,0,7,9,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step123709 : Forces 13 101 11 [1,3,10,5,0,7,9,8,0,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x19316a32625029271493111ca40c51862883142),(714,p 0x19316a2a525025271a2948),(1072,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step123710 : Forces 13 101 11 [1,3,0,5,10,7,9,8,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step123711 : Forces 13 101 11 [1,3,0,5,0,7,9,8,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step123712 : Forces 13 101 11 [1,3,0,5,0,7,9,8,0,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step67659 : Forces 13 101 10 [1,3,0,5,0,7,9,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step123708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123709⟩, True.intro⟩, step123710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123711⟩, True.intro⟩, step123712⟩, True.intro⟩
  decide +kernel

theorem step123713 : Forces 13 101 11 [1,3,0,5,0,7,0,8,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123714 : Forces 13 101 11 [1,3,10,5,0,7,0,8,9,6,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step123715 : Forces 13 101 11 [1,3,0,5,10,7,0,8,9,6,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step123716 : Forces 13 101 11 [1,3,0,5,0,7,10,8,9,6,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step197396 : Forces 13 101 12 [1,3,0,5,0,7,0,8,9,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197397 : Forces 13 101 12 [1,3,11,5,0,7,0,8,9,6,10,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197398 : Forces 13 101 12 [1,3,0,5,11,7,0,8,9,6,10,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step197399 : Forces 13 101 12 [1,3,0,5,0,7,11,8,9,6,10,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step123717 : Forces 13 101 11 [1,3,0,5,0,7,0,8,9,6,10,2] [] Required := by
  refine splitGap ?_ step197396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197397⟩, True.intro⟩, step197398⟩, True.intro⟩, step197399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67660 : Forces 13 101 10 [1,3,0,5,0,7,0,8,9,6,0,2] [] Required := by
  refine splitGap ?_ step123713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123714⟩, True.intro⟩, step123715⟩, True.intro⟩, step123716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123717⟩, True.intro⟩
  decide +kernel

theorem step123718 : Forces 13 101 11 [1,3,0,5,0,7,0,8,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123719 : Forces 13 101 11 [1,3,10,5,0,7,0,8,0,6,9,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step123720 : Forces 13 101 11 [1,3,0,5,10,7,0,8,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step123721 : Forces 13 101 11 [1,3,0,5,0,7,10,8,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step286837 : Forces 13 101 13 [1,3,0,5,0,7,0,8,10,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step286838 : Forces 13 101 13 [1,3,12,5,0,7,0,8,10,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step286839 : Forces 13 101 13 [1,3,0,5,12,7,0,8,10,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step286840 : Forces 13 101 13 [1,3,0,5,0,7,12,8,10,6,9,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step197400 : Forces 13 101 12 [1,3,0,5,0,7,0,8,10,6,9,2] [] Required := by
  refine splitGap ?_ step286837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286838⟩, True.intro⟩, step286839⟩, True.intro⟩, step286840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123722 : Forces 13 101 11 [1,3,0,5,0,7,0,8,10,6,9,2] [] Required := by
  refine advance 10 12 ?_ step197400
  decide +kernel

theorem step67661 : Forces 13 101 10 [1,3,0,5,0,7,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step123718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123719⟩, True.intro⟩, step123720⟩, True.intro⟩, step123721⟩, True.intro⟩, step123722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31874 : Forces 13 101 9 [1,3,0,5,0,7,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step67656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67657⟩, True.intro⟩, step67658⟩, True.intro⟩, step67659⟩, True.intro⟩, step67660⟩, True.intro⟩, step67661⟩, True.intro⟩
  decide +kernel

theorem step67662 : Forces 13 101 10 [1,3,0,5,0,7,0,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67663 : Forces 13 101 10 [1,3,9,5,0,7,0,0,8,6,0,2] [] Required := by
  refine collision 2 4 8 10 14 ?_
  decide +kernel

theorem step67664 : Forces 13 101 10 [1,3,0,5,9,7,0,0,8,6,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step67665 : Forces 13 101 10 [1,3,0,5,0,7,9,0,8,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step123723 : Forces 13 101 11 [1,3,0,5,0,7,0,9,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123724 : Forces 13 101 11 [1,3,10,5,0,7,0,9,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step123725 : Forces 13 101 11 [1,3,0,5,10,7,0,9,8,6,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step123726 : Forces 13 101 11 [1,3,0,5,0,7,10,9,8,6,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step123727 : Forces 13 101 11 [1,3,0,5,0,7,0,9,8,6,10,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step67666 : Forces 13 101 10 [1,3,0,5,0,7,0,9,8,6,0,2] [] Required := by
  refine splitGap ?_ step123723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123724⟩, True.intro⟩, step123725⟩, True.intro⟩, step123726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123727⟩, True.intro⟩
  decide +kernel

theorem step123728 : Forces 13 101 11 [1,3,0,5,0,7,0,0,8,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123729 : Forces 13 101 11 [1,3,10,5,0,7,0,0,8,6,9,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step123730 : Forces 13 101 11 [1,3,0,5,10,7,0,0,8,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step123731 : Forces 13 101 11 [1,3,0,5,0,7,10,0,8,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step123732 : Forces 13 101 11 [1,3,0,5,0,7,0,10,8,6,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step67667 : Forces 13 101 10 [1,3,0,5,0,7,0,0,8,6,9,2] [] Required := by
  refine splitGap ?_ step123728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123729⟩, True.intro⟩, step123730⟩, True.intro⟩, step123731⟩, step123732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31875 : Forces 13 101 9 [1,3,0,5,0,7,0,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step67662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67663⟩, True.intro⟩, step67664⟩, True.intro⟩, step67665⟩, step67666⟩, True.intro⟩, True.intro⟩, step67667⟩, True.intro⟩
  decide +kernel

theorem step67668 : Forces 13 101 10 [1,3,0,5,0,7,0,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67669 : Forces 13 101 10 [1,3,9,5,0,7,0,0,0,6,8,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step67670 : Forces 13 101 10 [1,3,0,5,9,7,0,0,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step67671 : Forces 13 101 10 [1,3,0,5,0,7,9,0,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step197401 : Forces 13 101 12 [1,3,0,5,0,7,0,9,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197402 : Forces 13 101 12 [1,3,11,5,0,7,0,9,0,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step197403 : Forces 13 101 12 [1,3,0,5,11,7,0,9,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step286841 : Forces 13 101 13 [1,3,0,5,0,7,11,9,0,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step286842 : Forces 13 101 13 [1,3,12,5,0,7,11,9,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step367146 : Forces 13 101 14 [1,3,0,5,12,7,11,9,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step367147 : Forces 13 101 14 [1,3,13,5,12,7,11,9,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step367148 : Forces 13 101 14 [1,3,0,5,12,7,11,9,13,6,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step286843 : Forces 13 101 13 [1,3,0,5,12,7,11,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step367146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286844 : Forces 13 101 13 [1,3,0,5,0,7,11,9,12,6,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step197404 : Forces 13 101 12 [1,3,0,5,0,7,11,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step286841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286842⟩, True.intro⟩, step286843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286845 : Forces 13 101 13 [1,3,0,5,0,7,0,9,11,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step286846 : Forces 13 101 13 [1,3,12,5,0,7,0,9,11,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step286847 : Forces 13 101 13 [1,3,0,5,12,7,0,9,11,6,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step367149 : Forces 13 101 14 [1,3,0,5,0,7,12,9,11,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step367150 : Forces 13 101 14 [1,3,13,5,0,7,12,9,11,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step367151 : Forces 13 101 14 [1,3,0,5,13,7,12,9,11,6,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step286848 : Forces 13 101 13 [1,3,0,5,0,7,12,9,11,6,8,2] [] Required := by
  refine splitGap ?_ step367149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367150⟩, True.intro⟩, step367151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197405 : Forces 13 101 12 [1,3,0,5,0,7,0,9,11,6,8,2] [] Required := by
  refine splitGap ?_ step286845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286846⟩, True.intro⟩, step286847⟩, True.intro⟩, step286848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123733 : Forces 13 101 11 [1,3,0,5,0,7,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step197401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197402⟩, True.intro⟩, step197403⟩, True.intro⟩, step197404⟩, True.intro⟩, step197405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67672 : Forces 13 101 10 [1,3,0,5,0,7,0,9,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step123733
  decide +kernel

theorem step197406 : Forces 13 101 12 [1,3,0,5,0,7,0,0,9,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197407 : Forces 13 101 12 [1,3,11,5,0,7,0,0,9,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step197408 : Forces 13 101 12 [1,3,0,5,11,7,0,0,9,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step286849 : Forces 13 101 13 [1,3,0,5,0,7,11,0,9,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286850 : Forces 13 101 13 [1,3,12,5,0,7,11,0,9,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step367152 : Forces 13 101 14 [1,3,0,5,12,7,11,0,9,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step367153 : Forces 13 101 14 [1,3,13,5,12,7,11,0,9,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step367154 : Forces 13 101 14 [1,3,0,5,12,7,11,13,9,6,8,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step286851 : Forces 13 101 13 [1,3,0,5,12,7,11,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step367152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286852 : Forces 13 101 13 [1,3,0,5,0,7,11,12,9,6,8,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step197409 : Forces 13 101 12 [1,3,0,5,0,7,11,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step286849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286850⟩, True.intro⟩, step286851⟩, True.intro⟩, True.intro⟩, step286852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286853 : Forces 13 101 13 [1,3,0,5,0,7,0,11,9,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step286854 : Forces 13 101 13 [1,3,12,5,0,7,0,11,9,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step367155 : Forces 13 101 14 [1,3,0,5,12,7,0,11,9,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step367156 : Forces 13 101 14 [1,3,13,5,12,7,0,11,9,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step367157 : Forces 13 101 14 [1,3,0,5,12,7,13,11,9,6,8,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step286855 : Forces 13 101 13 [1,3,0,5,12,7,0,11,9,6,8,2] [] Required := by
  refine splitGap ?_ step367155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286856 : Forces 13 101 13 [1,3,0,5,0,7,12,11,9,6,8,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step197410 : Forces 13 101 12 [1,3,0,5,0,7,0,11,9,6,8,2] [] Required := by
  refine splitGap ?_ step286853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286854⟩, True.intro⟩, step286855⟩, True.intro⟩, step286856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123734 : Forces 13 101 11 [1,3,0,5,0,7,0,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step197406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197407⟩, True.intro⟩, step197408⟩, True.intro⟩, step197409⟩, step197410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67673 : Forces 13 101 10 [1,3,0,5,0,7,0,0,9,6,8,2] [] Required := by
  refine advance 10 12 ?_ step123734
  decide +kernel

theorem step31876 : Forces 13 101 9 [1,3,0,5,0,7,0,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step67668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67669⟩, True.intro⟩, step67670⟩, True.intro⟩, step67671⟩, step67672⟩, step67673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14374 : Forces 13 101 8 [1,3,0,5,0,7,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step31870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31871⟩, True.intro⟩, step31872⟩, True.intro⟩, step31873⟩, step31874⟩, step31875⟩, True.intro⟩, step31876⟩, True.intro⟩
  decide +kernel

theorem step31877 : Forces 13 101 9 [1,3,0,5,0,0,7,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step31878 : Forces 13 101 9 [1,3,8,5,0,0,7,0,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step67674 : Forces 13 101 10 [1,3,0,5,8,0,7,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67675 : Forces 13 101 10 [1,3,9,5,8,0,7,0,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step123735 : Forces 13 101 11 [1,3,0,5,8,9,7,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step123736 : Forces 13 101 11 [1,3,10,5,8,9,7,0,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step123737 : Forces 13 101 11 [1,3,0,5,8,9,7,10,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step123738 : Forces 13 101 11 [1,3,0,5,8,9,7,0,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step123739 : Forces 13 101 11 [1,3,0,5,8,9,7,0,0,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step67676 : Forces 13 101 10 [1,3,0,5,8,9,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step123735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123737⟩, step123738⟩, True.intro⟩, step123739⟩, True.intro⟩
  decide +kernel

theorem step123740 : Forces 13 101 11 [1,3,0,5,8,0,7,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123741 : Forces 13 101 11 [1,3,10,5,8,0,7,9,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step123742 : Forces 13 101 11 [1,3,0,5,8,10,7,9,0,6,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c98940a49c4a4c34518828c2),(527,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step123743 : Forces 13 101 11 [1,3,0,5,8,0,7,9,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step123744 : Forces 13 101 11 [1,3,0,5,8,0,7,9,0,6,10,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step67677 : Forces 13 101 10 [1,3,0,5,8,0,7,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step123740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123741⟩, True.intro⟩, True.intro⟩, step123742⟩, True.intro⟩, True.intro⟩, step123743⟩, True.intro⟩, step123744⟩, True.intro⟩
  decide +kernel

theorem step123745 : Forces 13 101 11 [1,3,0,5,8,0,7,0,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123746 : Forces 13 101 11 [1,3,10,5,8,0,7,0,9,6,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step197411 : Forces 13 101 12 [1,3,0,5,8,10,7,0,9,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step197412 : Forces 13 101 12 [1,3,11,5,8,10,7,0,9,6,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step197413 : Forces 13 101 12 [1,3,0,5,8,10,7,11,9,6,0,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step197414 : Forces 13 101 12 [1,3,0,5,8,10,7,0,9,6,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step123747 : Forces 13 101 11 [1,3,0,5,8,10,7,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step197411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197413⟩, True.intro⟩, True.intro⟩, step197414⟩, True.intro⟩
  decide +kernel

theorem step123748 : Forces 13 101 11 [1,3,0,5,8,0,7,10,9,6,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step197415 : Forces 13 101 12 [1,3,0,5,8,0,7,0,9,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step197416 : Forces 13 101 12 [1,3,11,5,8,0,7,0,9,6,10,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197417 : Forces 13 101 12 [1,3,0,5,8,11,7,0,9,6,10,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step197418 : Forces 13 101 12 [1,3,0,5,8,0,7,11,9,6,10,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step123749 : Forces 13 101 11 [1,3,0,5,8,0,7,0,9,6,10,2] [] Required := by
  refine splitGap ?_ step197415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197416⟩, True.intro⟩, True.intro⟩, step197417⟩, True.intro⟩, step197418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67678 : Forces 13 101 10 [1,3,0,5,8,0,7,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step123745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123746⟩, True.intro⟩, True.intro⟩, step123747⟩, True.intro⟩, step123748⟩, True.intro⟩, True.intro⟩, step123749⟩, True.intro⟩
  decide +kernel

theorem step123750 : Forces 13 101 11 [1,3,0,5,8,0,7,0,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123751 : Forces 13 101 11 [1,3,10,5,8,0,7,0,0,6,9,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step123752 : Forces 13 101 11 [1,3,0,5,8,10,7,0,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step123753 : Forces 13 101 11 [1,3,0,5,8,0,7,10,0,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step286857 : Forces 13 101 13 [1,3,0,5,8,0,7,0,10,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step286858 : Forces 13 101 13 [1,3,12,5,8,0,7,0,10,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step286859 : Forces 13 101 13 [1,3,0,5,8,12,7,0,10,6,9,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step413185 : Forces 13 101 15 [1,3,0,5,8,0,7,12,10,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413186 : Forces 13 101 15 [1,3,14,5,8,0,7,12,10,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413187 : Forces 13 101 15 [1,3,0,5,8,14,7,12,10,6,9,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step367158 : Forces 13 101 14 [1,3,0,5,8,0,7,12,10,6,9,2] [] Required := by
  refine splitGap ?_ step413185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413186⟩, True.intro⟩, True.intro⟩, step413187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286860 : Forces 13 101 13 [1,3,0,5,8,0,7,12,10,6,9,2] [] Required := by
  refine advance 3 5 ?_ step367158
  decide +kernel

theorem step197419 : Forces 13 101 12 [1,3,0,5,8,0,7,0,10,6,9,2] [] Required := by
  refine splitGap ?_ step286857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286858⟩, True.intro⟩, True.intro⟩, step286859⟩, True.intro⟩, step286860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123754 : Forces 13 101 11 [1,3,0,5,8,0,7,0,10,6,9,2] [] Required := by
  refine advance 10 12 ?_ step197419
  decide +kernel

theorem step67679 : Forces 13 101 10 [1,3,0,5,8,0,7,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step123750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123751⟩, True.intro⟩, True.intro⟩, step123752⟩, True.intro⟩, step123753⟩, step123754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31879 : Forces 13 101 9 [1,3,0,5,8,0,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step67674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67675⟩, True.intro⟩, True.intro⟩, step67676⟩, True.intro⟩, step67677⟩, step67678⟩, True.intro⟩, step67679⟩, True.intro⟩
  decide +kernel

theorem step67680 : Forces 13 101 10 [1,3,0,5,0,8,7,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step67681 : Forces 13 101 10 [1,3,9,5,0,8,7,0,0,6,0,2] [] Required := by
  refine priced 10000 [(333,p 0x3262d4655290712830f1ca40c51852882942),(334,p 0x64c5a8caa4a0e21061e3148),(333,p 0x64c5a8ca64a0e21061e3148),(333,p 0x64c5a8aa64a0e21061a3148),(667,p 0x3262d44d321071a2948)] ?_
  decide +kernel

theorem step123755 : Forces 13 101 11 [1,3,0,5,9,8,7,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step123756 : Forces 13 101 11 [1,3,10,5,9,8,7,0,0,6,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step123757 : Forces 13 101 11 [1,3,0,5,9,8,7,10,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step197420 : Forces 13 101 12 [1,3,0,5,9,8,7,0,10,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step197421 : Forces 13 101 12 [1,3,11,5,9,8,7,0,10,6,0,2] [] Required := by
  refine collision 2 4 8 10 16 ?_
  decide +kernel

theorem step197422 : Forces 13 101 12 [1,3,0,5,9,8,7,11,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step197423 : Forces 13 101 12 [1,3,0,5,9,8,7,0,10,6,11,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step123758 : Forces 13 101 11 [1,3,0,5,9,8,7,0,10,6,0,2] [] Required := by
  refine splitGap ?_ step197420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197422⟩, True.intro⟩, True.intro⟩, step197423⟩, True.intro⟩
  decide +kernel

theorem step197424 : Forces 13 101 12 [1,3,0,5,9,8,7,0,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step197425 : Forces 13 101 12 [1,3,11,5,9,8,7,0,0,6,10,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197426 : Forces 13 101 12 [1,3,0,5,9,8,7,11,0,6,10,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step197427 : Forces 13 101 12 [1,3,0,5,9,8,7,0,11,6,10,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step123759 : Forces 13 101 11 [1,3,0,5,9,8,7,0,0,6,10,2] [] Required := by
  refine splitGap ?_ step197424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197426⟩, step197427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67682 : Forces 13 101 10 [1,3,0,5,9,8,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step123755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123757⟩, step123758⟩, True.intro⟩, step123759⟩, True.intro⟩
  decide +kernel

theorem step123760 : Forces 13 101 11 [1,3,0,5,0,8,7,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step123761 : Forces 13 101 11 [1,3,10,5,0,8,7,9,0,6,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step123762 : Forces 13 101 11 [1,3,0,5,10,8,7,9,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step123763 : Forces 13 101 11 [1,3,0,5,0,8,7,9,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step123764 : Forces 13 101 11 [1,3,0,5,0,8,7,9,0,6,10,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step67683 : Forces 13 101 10 [1,3,0,5,0,8,7,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step123760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123761⟩, True.intro⟩, step123762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123763⟩, True.intro⟩, step123764⟩, True.intro⟩
  decide +kernel

theorem step67684 : Forces 13 101 10 [1,3,0,5,0,8,7,0,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step67685 : Forces 13 101 10 [1,3,0,5,0,8,7,0,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step31880 : Forces 13 101 9 [1,3,0,5,0,8,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step67680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67681⟩, True.intro⟩, step67682⟩, True.intro⟩, True.intro⟩, step67683⟩, step67684⟩, True.intro⟩, step67685⟩, True.intro⟩
  decide +kernel

theorem step67686 : Forces 13 101 10 [1,3,0,5,0,0,7,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step67687 : Forces 13 101 10 [1,3,9,5,0,0,7,8,0,6,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d464a4a0524e4cf18a40a51852882942),(238,p 0x64c5a8a94940949c89a2948),(1191,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step123765 : Forces 13 101 11 [1,3,0,5,9,0,7,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123766 : Forces 13 101 11 [1,3,10,5,9,0,7,8,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step197428 : Forces 13 101 12 [1,3,0,5,9,10,7,8,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step197429 : Forces 13 101 12 [1,3,11,5,9,10,7,8,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step197430 : Forces 13 101 12 [1,3,0,5,9,10,7,8,11,6,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step197431 : Forces 13 101 12 [1,3,0,5,9,10,7,8,0,6,11,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step123767 : Forces 13 101 11 [1,3,0,5,9,10,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step197428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197430⟩, True.intro⟩, step197431⟩, True.intro⟩
  decide +kernel

theorem step123768 : Forces 13 101 11 [1,3,0,5,9,0,7,8,10,6,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step197432 : Forces 13 101 12 [1,3,0,5,9,0,7,8,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step197433 : Forces 13 101 12 [1,3,11,5,9,0,7,8,0,6,10,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197434 : Forces 13 101 12 [1,3,0,5,9,11,7,8,0,6,10,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step197435 : Forces 13 101 12 [1,3,0,5,9,0,7,8,11,6,10,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(278,p 0x44731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step123769 : Forces 13 101 11 [1,3,0,5,9,0,7,8,0,6,10,2] [] Required := by
  refine splitGap ?_ step197432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197433⟩, True.intro⟩, True.intro⟩, step197434⟩, True.intro⟩, True.intro⟩, step197435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67688 : Forces 13 101 10 [1,3,0,5,9,0,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step123765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123766⟩, True.intro⟩, True.intro⟩, step123767⟩, True.intro⟩, True.intro⟩, step123768⟩, True.intro⟩, step123769⟩, True.intro⟩
  decide +kernel

theorem step123770 : Forces 13 101 11 [1,3,0,5,0,9,7,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step123771 : Forces 13 101 11 [1,3,10,5,0,9,7,8,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step123772 : Forces 13 101 11 [1,3,0,5,10,9,7,8,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step123773 : Forces 13 101 11 [1,3,0,5,0,9,7,8,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step123774 : Forces 13 101 11 [1,3,0,5,0,9,7,8,0,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step67689 : Forces 13 101 10 [1,3,0,5,0,9,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step123770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123771⟩, True.intro⟩, step123772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123773⟩, True.intro⟩, step123774⟩, True.intro⟩
  decide +kernel

theorem step67690 : Forces 13 101 10 [1,3,0,5,0,0,7,8,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step67691 : Forces 13 101 10 [1,3,0,5,0,0,7,8,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step31881 : Forces 13 101 9 [1,3,0,5,0,0,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step67686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67687⟩, True.intro⟩, step67688⟩, step67689⟩, True.intro⟩, True.intro⟩, step67690⟩, True.intro⟩, step67691⟩, True.intro⟩
  decide +kernel

theorem step67692 : Forces 13 101 10 [1,3,0,5,0,0,7,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step67693 : Forces 13 101 10 [1,3,9,5,0,0,7,0,8,6,0,2] [] Required := by
  refine collision 2 4 8 10 14 ?_
  decide +kernel

theorem step67694 : Forces 13 101 10 [1,3,0,5,9,0,7,0,8,6,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step67695 : Forces 13 101 10 [1,3,0,5,0,9,7,0,8,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step67696 : Forces 13 101 10 [1,3,0,5,0,0,7,9,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step123775 : Forces 13 101 11 [1,3,0,5,0,0,7,0,8,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step123776 : Forces 13 101 11 [1,3,10,5,0,0,7,0,8,6,9,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step123777 : Forces 13 101 11 [1,3,0,5,10,0,7,0,8,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step123778 : Forces 13 101 11 [1,3,0,5,0,10,7,0,8,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step123779 : Forces 13 101 11 [1,3,0,5,0,0,7,10,8,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step67697 : Forces 13 101 10 [1,3,0,5,0,0,7,0,8,6,9,2] [] Required := by
  refine splitGap ?_ step123775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123776⟩, True.intro⟩, step123777⟩, step123778⟩, True.intro⟩, step123779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31882 : Forces 13 101 9 [1,3,0,5,0,0,7,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step67692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67693⟩, True.intro⟩, step67694⟩, step67695⟩, True.intro⟩, step67696⟩, True.intro⟩, True.intro⟩, step67697⟩, True.intro⟩
  decide +kernel

theorem step67698 : Forces 13 101 10 [1,3,0,5,0,0,7,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step67699 : Forces 13 101 10 [1,3,9,5,0,0,7,0,0,6,8,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step67700 : Forces 13 101 10 [1,3,0,5,9,0,7,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step67701 : Forces 13 101 10 [1,3,0,5,0,9,7,0,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step67702 : Forces 13 101 10 [1,3,0,5,0,0,7,9,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step197436 : Forces 13 101 12 [1,3,0,5,0,0,7,0,9,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step197437 : Forces 13 101 12 [1,3,11,5,0,0,7,0,9,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step197438 : Forces 13 101 12 [1,3,0,5,11,0,7,0,9,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step286861 : Forces 13 101 13 [1,3,0,5,0,11,7,0,9,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286862 : Forces 13 101 13 [1,3,12,5,0,11,7,0,9,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step286863 : Forces 13 101 13 [1,3,0,5,12,11,7,0,9,6,8,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step286864 : Forces 13 101 13 [1,3,0,5,0,11,7,12,9,6,8,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step197439 : Forces 13 101 12 [1,3,0,5,0,11,7,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step286861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286862⟩, True.intro⟩, step286863⟩, True.intro⟩, True.intro⟩, step286864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197440 : Forces 13 101 12 [1,3,0,5,0,0,7,11,9,6,8,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step123780 : Forces 13 101 11 [1,3,0,5,0,0,7,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step197436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197437⟩, True.intro⟩, step197438⟩, step197439⟩, True.intro⟩, step197440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67703 : Forces 13 101 10 [1,3,0,5,0,0,7,0,9,6,8,2] [] Required := by
  refine advance 10 12 ?_ step123780
  decide +kernel

theorem step31883 : Forces 13 101 9 [1,3,0,5,0,0,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step67698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67699⟩, True.intro⟩, step67700⟩, step67701⟩, True.intro⟩, step67702⟩, step67703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14375 : Forces 13 101 8 [1,3,0,5,0,0,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step31877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31878⟩, True.intro⟩, step31879⟩, step31880⟩, True.intro⟩, step31881⟩, step31882⟩, True.intro⟩, step31883⟩, True.intro⟩
  decide +kernel

end Pure13L101
