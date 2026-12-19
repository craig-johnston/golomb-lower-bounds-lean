import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47028 : Forces 13 101 9 [3,1,0,6,0,0,0,7,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step47029 : Forces 13 101 9 [3,1,8,6,0,0,0,7,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c98941755320a41051862883142),(104,p 0x64c5a8c9894175531ca40e51862883142),(48,p 0x64c5a8c9894175511ca40e51862883142),(19,p 0x64c5a8c9894174511ca40e51852882942),(200,p 0x64c5a8c98941745118a40c51852882942),(200,p 0x64c5a8c98941545118a40c51852882942),(19,p 0x64c5a8c96941545118a40c51852882942),(19,p 0x64c5a8c96941144f18a40a51852882942),(57,p 0x19316a325a504513c52902946),(38,p 0x19316a3252504513c52902946),(19,p 0x19316a2a52504513452902946),(915,p 0xc98b50a4a489e314a)] ?_
  decide +kernel

theorem step96451 : Forces 13 101 10 [3,1,0,6,8,0,0,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step96452 : Forces 13 101 10 [3,1,9,6,8,0,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step96453 : Forces 13 101 10 [3,1,0,6,8,9,0,7,0,5,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step96454 : Forces 13 101 10 [3,1,0,6,8,0,9,7,0,5,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step96455 : Forces 13 101 10 [3,1,0,6,8,0,0,7,9,5,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step96456 : Forces 13 101 10 [3,1,0,6,8,0,0,7,0,5,9,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step47030 : Forces 13 101 9 [3,1,0,6,8,0,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step96451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96452⟩, True.intro⟩, True.intro⟩, step96453⟩, step96454⟩, True.intro⟩, step96455⟩, True.intro⟩, step96456⟩, True.intro⟩
  decide +kernel

theorem step96457 : Forces 13 101 10 [3,1,0,6,0,8,0,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step96458 : Forces 13 101 10 [3,1,9,6,0,8,0,7,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step96459 : Forces 13 101 10 [3,1,0,6,9,8,0,7,0,5,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step161412 : Forces 13 101 11 [3,1,0,6,0,8,9,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161413 : Forces 13 101 11 [3,1,10,6,0,8,9,7,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step161414 : Forces 13 101 11 [3,1,0,6,10,8,9,7,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step161415 : Forces 13 101 11 [3,1,0,6,0,8,9,7,10,5,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step161416 : Forces 13 101 11 [3,1,0,6,0,8,9,7,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step96460 : Forces 13 101 10 [3,1,0,6,0,8,9,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step161412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161413⟩, True.intro⟩, step161414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161415⟩, True.intro⟩, step161416⟩, True.intro⟩
  decide +kernel

theorem step96461 : Forces 13 101 10 [3,1,0,6,0,8,0,7,9,5,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step161417 : Forces 13 101 11 [3,1,0,6,0,8,0,7,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161418 : Forces 13 101 11 [3,1,10,6,0,8,0,7,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step161419 : Forces 13 101 11 [3,1,0,6,10,8,0,7,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step342723 : Forces 13 101 13 [3,1,0,6,0,8,10,7,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342724 : Forces 13 101 13 [3,1,12,6,0,8,10,7,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step342725 : Forces 13 101 13 [3,1,0,6,12,8,10,7,0,5,9,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step342726 : Forces 13 101 13 [3,1,0,6,0,8,10,7,12,5,9,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step246530 : Forces 13 101 12 [3,1,0,6,0,8,10,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step342723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342724⟩, True.intro⟩, step342725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161420 : Forces 13 101 11 [3,1,0,6,0,8,10,7,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246530
  decide +kernel

theorem step161421 : Forces 13 101 11 [3,1,0,6,0,8,0,7,10,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step96462 : Forces 13 101 10 [3,1,0,6,0,8,0,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step161417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161418⟩, True.intro⟩, step161419⟩, True.intro⟩, step161420⟩, True.intro⟩, step161421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47031 : Forces 13 101 9 [3,1,0,6,0,8,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step96457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96458⟩, True.intro⟩, step96459⟩, True.intro⟩, step96460⟩, True.intro⟩, step96461⟩, True.intro⟩, step96462⟩, True.intro⟩
  decide +kernel

theorem step96463 : Forces 13 101 10 [3,1,0,6,0,0,8,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step96464 : Forces 13 101 10 [3,1,9,6,0,0,8,7,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step96465 : Forces 13 101 10 [3,1,0,6,9,0,8,7,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step161422 : Forces 13 101 11 [3,1,0,6,0,9,8,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161423 : Forces 13 101 11 [3,1,10,6,0,9,8,7,0,5,0,2] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step161424 : Forces 13 101 11 [3,1,0,6,10,9,8,7,0,5,0,2] [] Required := by
  refine priced 11 [(1,p 0x64c5a8c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step161425 : Forces 13 101 11 [3,1,0,6,0,9,8,7,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step161426 : Forces 13 101 11 [3,1,0,6,0,9,8,7,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step96466 : Forces 13 101 10 [3,1,0,6,0,9,8,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step161422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161423⟩, True.intro⟩, step161424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161425⟩, True.intro⟩, step161426⟩, True.intro⟩
  decide +kernel

theorem step96467 : Forces 13 101 10 [3,1,0,6,0,0,8,7,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step161427 : Forces 13 101 11 [3,1,0,6,0,0,8,7,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step161428 : Forces 13 101 11 [3,1,10,6,0,0,8,7,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step161429 : Forces 13 101 11 [3,1,0,6,10,0,8,7,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step342727 : Forces 13 101 13 [3,1,0,6,0,10,8,7,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342728 : Forces 13 101 13 [3,1,12,6,0,10,8,7,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step342729 : Forces 13 101 13 [3,1,0,6,12,10,8,7,0,5,9,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step342730 : Forces 13 101 13 [3,1,0,6,0,10,8,7,12,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step246531 : Forces 13 101 12 [3,1,0,6,0,10,8,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step342727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342728⟩, True.intro⟩, step342729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161430 : Forces 13 101 11 [3,1,0,6,0,10,8,7,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246531
  decide +kernel

theorem step161431 : Forces 13 101 11 [3,1,0,6,0,0,8,7,10,5,9,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step96468 : Forces 13 101 10 [3,1,0,6,0,0,8,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step161427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161428⟩, True.intro⟩, step161429⟩, step161430⟩, True.intro⟩, True.intro⟩, step161431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47032 : Forces 13 101 9 [3,1,0,6,0,0,8,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step96463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96464⟩, True.intro⟩, step96465⟩, step96466⟩, True.intro⟩, True.intro⟩, step96467⟩, True.intro⟩, step96468⟩, True.intro⟩
  decide +kernel

theorem step47033 : Forces 13 101 9 [3,1,0,6,0,0,0,7,8,5,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d23168269a239482c518828c2),(666,p 0x3262d431692689e314824418820c2)] ?_
  decide +kernel

theorem step96469 : Forces 13 101 10 [3,1,0,6,0,0,0,7,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step96470 : Forces 13 101 10 [3,1,9,6,0,0,0,7,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step96471 : Forces 13 101 10 [3,1,0,6,9,0,0,7,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step246532 : Forces 13 101 12 [3,1,0,6,0,9,0,7,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246533 : Forces 13 101 12 [3,1,11,6,0,9,0,7,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step342731 : Forces 13 101 13 [3,1,0,6,11,9,0,7,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step342732 : Forces 13 101 13 [3,1,12,6,11,9,0,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430871 : Forces 13 101 15 [3,1,0,6,11,9,12,7,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430872 : Forces 13 101 15 [3,1,14,6,11,9,12,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430873 : Forces 13 101 15 [3,1,0,6,11,9,12,7,14,5,8,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step400709 : Forces 13 101 14 [3,1,0,6,11,9,12,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step430871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342733 : Forces 13 101 13 [3,1,0,6,11,9,12,7,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400709
  decide +kernel

theorem step342734 : Forces 13 101 13 [3,1,0,6,11,9,0,7,12,5,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step246534 : Forces 13 101 12 [3,1,0,6,11,9,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step342731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342733⟩, True.intro⟩, step342734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342735 : Forces 13 101 13 [3,1,0,6,0,9,11,7,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342736 : Forces 13 101 13 [3,1,12,6,0,9,11,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step342737 : Forces 13 101 13 [3,1,0,6,12,9,11,7,0,5,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step342738 : Forces 13 101 13 [3,1,0,6,0,9,11,7,12,5,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step246535 : Forces 13 101 12 [3,1,0,6,0,9,11,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step342735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342736⟩, True.intro⟩, step342737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246536 : Forces 13 101 12 [3,1,0,6,0,9,0,7,11,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161432 : Forces 13 101 11 [3,1,0,6,0,9,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step246532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246533⟩, True.intro⟩, step246534⟩, True.intro⟩, step246535⟩, True.intro⟩, step246536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96472 : Forces 13 101 10 [3,1,0,6,0,9,0,7,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step161432
  decide +kernel

theorem step246537 : Forces 13 101 12 [3,1,0,6,0,0,9,7,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step246538 : Forces 13 101 12 [3,1,11,6,0,0,9,7,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step342739 : Forces 13 101 13 [3,1,0,6,11,0,9,7,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step342740 : Forces 13 101 13 [3,1,12,6,11,0,9,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430874 : Forces 13 101 15 [3,1,0,6,11,12,9,7,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430875 : Forces 13 101 15 [3,1,14,6,11,12,9,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430876 : Forces 13 101 15 [3,1,0,6,11,12,9,7,14,5,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step400710 : Forces 13 101 14 [3,1,0,6,11,12,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step430874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342741 : Forces 13 101 13 [3,1,0,6,11,12,9,7,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400710
  decide +kernel

theorem step342742 : Forces 13 101 13 [3,1,0,6,11,0,9,7,12,5,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step246539 : Forces 13 101 12 [3,1,0,6,11,0,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step342739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342740⟩, True.intro⟩, True.intro⟩, step342741⟩, True.intro⟩, True.intro⟩, step342742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342743 : Forces 13 101 13 [3,1,0,6,0,11,9,7,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342744 : Forces 13 101 13 [3,1,12,6,0,11,9,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430877 : Forces 13 101 15 [3,1,0,6,12,11,9,7,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430878 : Forces 13 101 15 [3,1,14,6,12,11,9,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430879 : Forces 13 101 15 [3,1,0,6,12,11,9,7,14,5,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step400711 : Forces 13 101 14 [3,1,0,6,12,11,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step430877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342745 : Forces 13 101 13 [3,1,0,6,12,11,9,7,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400711
  decide +kernel

theorem step342746 : Forces 13 101 13 [3,1,0,6,0,11,9,7,12,5,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step246540 : Forces 13 101 12 [3,1,0,6,0,11,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step342743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342744⟩, True.intro⟩, step342745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246541 : Forces 13 101 12 [3,1,0,6,0,0,9,7,11,5,8,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step161433 : Forces 13 101 11 [3,1,0,6,0,0,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step246537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246538⟩, True.intro⟩, step246539⟩, step246540⟩, True.intro⟩, True.intro⟩, step246541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96473 : Forces 13 101 10 [3,1,0,6,0,0,9,7,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step161433
  decide +kernel

theorem step96474 : Forces 13 101 10 [3,1,0,6,0,0,0,7,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step47034 : Forces 13 101 9 [3,1,0,6,0,0,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step96469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96470⟩, True.intro⟩, step96471⟩, step96472⟩, step96473⟩, True.intro⟩, step96474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20512 : Forces 13 101 8 [3,1,0,6,0,0,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step47028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47029⟩, True.intro⟩, step47030⟩, step47031⟩, step47032⟩, True.intro⟩, step47033⟩, True.intro⟩, step47034⟩, True.intro⟩
  decide +kernel

theorem step20513 : Forces 13 101 8 [3,1,0,6,0,0,0,0,7,5,0,2] [] Required := by
  refine priced 10002 [(476,p 0xc98b50c5a4caa89e39482c518828c2),(238,p 0xc98b50c5a4caa89e394824418820c2),(715,p 0xc98b50c5a4aa679e394824418820c2)] ?_
  decide +kernel

theorem step47035 : Forces 13 101 9 [3,1,0,6,0,0,0,0,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step47036 : Forces 13 101 9 [3,1,8,6,0,0,0,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47037 : Forces 13 101 9 [3,1,0,6,8,0,0,0,0,5,7,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step161434 : Forces 13 101 11 [3,1,0,6,0,8,0,0,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161435 : Forces 13 101 11 [3,1,10,6,0,8,0,0,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step246542 : Forces 13 101 12 [3,1,0,6,10,8,0,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step246543 : Forces 13 101 12 [3,1,11,6,10,8,0,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400712 : Forces 13 101 14 [3,1,0,6,10,8,11,0,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step400713 : Forces 13 101 14 [3,1,13,6,10,8,11,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400714 : Forces 13 101 14 [3,1,0,6,10,8,11,13,0,5,7,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step400715 : Forces 13 101 14 [3,1,0,6,10,8,11,0,13,5,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step342747 : Forces 13 101 13 [3,1,0,6,10,8,11,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step400712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400714⟩, step400715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246544 : Forces 13 101 12 [3,1,0,6,10,8,11,0,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342747
  decide +kernel

theorem step400716 : Forces 13 101 14 [3,1,0,6,10,8,0,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step400717 : Forces 13 101 14 [3,1,13,6,10,8,0,11,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400718 : Forces 13 101 14 [3,1,0,6,10,8,13,11,0,5,7,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step400719 : Forces 13 101 14 [3,1,0,6,10,8,0,11,13,5,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step342748 : Forces 13 101 13 [3,1,0,6,10,8,0,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step400716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400718⟩, True.intro⟩, step400719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246545 : Forces 13 101 12 [3,1,0,6,10,8,0,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342748
  decide +kernel

theorem step246546 : Forces 13 101 12 [3,1,0,6,10,8,0,0,11,5,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161436 : Forces 13 101 11 [3,1,0,6,10,8,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step246542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246544⟩, step246545⟩, step246546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246547 : Forces 13 101 12 [3,1,0,6,0,8,10,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step246548 : Forces 13 101 12 [3,1,11,6,0,8,10,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400720 : Forces 13 101 14 [3,1,0,6,11,8,10,0,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step400721 : Forces 13 101 14 [3,1,13,6,11,8,10,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443895 : Forces 13 101 16 [3,1,0,6,11,8,10,13,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443896 : Forces 13 101 16 [3,1,15,6,11,8,10,13,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step443897 : Forces 13 101 16 [3,1,0,6,11,8,10,13,15,5,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step430880 : Forces 13 101 15 [3,1,0,6,11,8,10,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step443895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400722 : Forces 13 101 14 [3,1,0,6,11,8,10,13,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430880
  decide +kernel

theorem step400723 : Forces 13 101 14 [3,1,0,6,11,8,10,0,13,5,7,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step342749 : Forces 13 101 13 [3,1,0,6,11,8,10,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step400720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400722⟩, step400723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246549 : Forces 13 101 12 [3,1,0,6,11,8,10,0,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342749
  decide +kernel

theorem step400724 : Forces 13 101 14 [3,1,0,6,0,8,10,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step400725 : Forces 13 101 14 [3,1,13,6,0,8,10,11,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400726 : Forces 13 101 14 [3,1,0,6,13,8,10,11,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step400727 : Forces 13 101 14 [3,1,0,6,0,8,10,11,13,5,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step342750 : Forces 13 101 13 [3,1,0,6,0,8,10,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step400724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400725⟩, True.intro⟩, step400726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246550 : Forces 13 101 12 [3,1,0,6,0,8,10,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342750
  decide +kernel

theorem step246551 : Forces 13 101 12 [3,1,0,6,0,8,10,0,11,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step161437 : Forces 13 101 11 [3,1,0,6,0,8,10,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step246547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246548⟩, True.intro⟩, step246549⟩, True.intro⟩, True.intro⟩, step246550⟩, step246551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246552 : Forces 13 101 12 [3,1,0,6,0,8,0,10,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246553 : Forces 13 101 12 [3,1,11,6,0,8,0,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400728 : Forces 13 101 14 [3,1,0,6,11,8,0,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step400729 : Forces 13 101 14 [3,1,13,6,11,8,0,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443898 : Forces 13 101 16 [3,1,0,6,11,8,13,10,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443899 : Forces 13 101 16 [3,1,15,6,11,8,13,10,0,5,7,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step443900 : Forces 13 101 16 [3,1,0,6,11,8,13,10,15,5,7,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step430881 : Forces 13 101 15 [3,1,0,6,11,8,13,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step443898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400730 : Forces 13 101 14 [3,1,0,6,11,8,13,10,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430881
  decide +kernel

theorem step400731 : Forces 13 101 14 [3,1,0,6,11,8,0,10,13,5,7,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step342751 : Forces 13 101 13 [3,1,0,6,11,8,0,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step400728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400730⟩, True.intro⟩, step400731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246554 : Forces 13 101 12 [3,1,0,6,11,8,0,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342751
  decide +kernel

theorem step400732 : Forces 13 101 14 [3,1,0,6,0,8,11,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step400733 : Forces 13 101 14 [3,1,13,6,0,8,11,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400734 : Forces 13 101 14 [3,1,0,6,13,8,11,10,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step400735 : Forces 13 101 14 [3,1,0,6,0,8,11,10,13,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step342752 : Forces 13 101 13 [3,1,0,6,0,8,11,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step400732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400733⟩, True.intro⟩, step400734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246555 : Forces 13 101 12 [3,1,0,6,0,8,11,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342752
  decide +kernel

theorem step246556 : Forces 13 101 12 [3,1,0,6,0,8,0,10,11,5,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step161438 : Forces 13 101 11 [3,1,0,6,0,8,0,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step246552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246553⟩, True.intro⟩, step246554⟩, True.intro⟩, step246555⟩, True.intro⟩, step246556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161439 : Forces 13 101 11 [3,1,0,6,0,8,0,0,10,5,7,2] [] Required := by
  refine priced 10002 [(1111,p 0x5d320e61e314824418820c2),(556,p 0x5511ce61e314824418820c2),(1111,p 0x739c294a)] ?_
  decide +kernel

theorem step96475 : Forces 13 101 10 [3,1,0,6,0,8,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step161434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161435⟩, True.intro⟩, step161436⟩, True.intro⟩, step161437⟩, step161438⟩, step161439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47038 : Forces 13 101 9 [3,1,0,6,0,8,0,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step96475
  decide +kernel

theorem step161440 : Forces 13 101 11 [3,1,0,6,0,0,8,0,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step161441 : Forces 13 101 11 [3,1,10,6,0,0,8,0,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step246557 : Forces 13 101 12 [3,1,0,6,10,0,8,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step246558 : Forces 13 101 12 [3,1,11,6,10,0,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400736 : Forces 13 101 14 [3,1,0,6,10,11,8,0,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step400737 : Forces 13 101 14 [3,1,13,6,10,11,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400738 : Forces 13 101 14 [3,1,0,6,10,11,8,13,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step400739 : Forces 13 101 14 [3,1,0,6,10,11,8,0,13,5,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step342753 : Forces 13 101 13 [3,1,0,6,10,11,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step400736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400738⟩, step400739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246559 : Forces 13 101 12 [3,1,0,6,10,11,8,0,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342753
  decide +kernel

theorem step400740 : Forces 13 101 14 [3,1,0,6,10,0,8,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400741 : Forces 13 101 14 [3,1,13,6,10,0,8,11,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443901 : Forces 13 101 16 [3,1,0,6,10,13,8,11,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443902 : Forces 13 101 16 [3,1,15,6,10,13,8,11,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step443903 : Forces 13 101 16 [3,1,0,6,10,13,8,11,15,5,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step430882 : Forces 13 101 15 [3,1,0,6,10,13,8,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step443901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400742 : Forces 13 101 14 [3,1,0,6,10,13,8,11,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430882
  decide +kernel

theorem step400743 : Forces 13 101 14 [3,1,0,6,10,0,8,11,13,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step342754 : Forces 13 101 13 [3,1,0,6,10,0,8,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step400740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400741⟩, True.intro⟩, True.intro⟩, step400742⟩, True.intro⟩, True.intro⟩, step400743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246560 : Forces 13 101 12 [3,1,0,6,10,0,8,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342754
  decide +kernel

theorem step246561 : Forces 13 101 12 [3,1,0,6,10,0,8,0,11,5,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161442 : Forces 13 101 11 [3,1,0,6,10,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step246557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246558⟩, True.intro⟩, True.intro⟩, step246559⟩, True.intro⟩, step246560⟩, step246561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246562 : Forces 13 101 12 [3,1,0,6,0,10,8,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step246563 : Forces 13 101 12 [3,1,11,6,0,10,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400744 : Forces 13 101 14 [3,1,0,6,11,10,8,0,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step400745 : Forces 13 101 14 [3,1,13,6,11,10,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400746 : Forces 13 101 14 [3,1,0,6,11,10,8,13,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step400747 : Forces 13 101 14 [3,1,0,6,11,10,8,0,13,5,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step342755 : Forces 13 101 13 [3,1,0,6,11,10,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step400744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400746⟩, step400747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246564 : Forces 13 101 12 [3,1,0,6,11,10,8,0,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342755
  decide +kernel

theorem step400748 : Forces 13 101 14 [3,1,0,6,0,10,8,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step400749 : Forces 13 101 14 [3,1,13,6,0,10,8,11,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400750 : Forces 13 101 14 [3,1,0,6,13,10,8,11,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step400751 : Forces 13 101 14 [3,1,0,6,0,10,8,11,13,5,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step342756 : Forces 13 101 13 [3,1,0,6,0,10,8,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step400748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400749⟩, True.intro⟩, step400750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246565 : Forces 13 101 12 [3,1,0,6,0,10,8,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342756
  decide +kernel

theorem step246566 : Forces 13 101 12 [3,1,0,6,0,10,8,0,11,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step161443 : Forces 13 101 11 [3,1,0,6,0,10,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step246562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246563⟩, True.intro⟩, step246564⟩, True.intro⟩, True.intro⟩, step246565⟩, step246566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246567 : Forces 13 101 12 [3,1,0,6,0,0,8,10,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step246568 : Forces 13 101 12 [3,1,11,6,0,0,8,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400752 : Forces 13 101 14 [3,1,0,6,11,0,8,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400753 : Forces 13 101 14 [3,1,13,6,11,0,8,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443904 : Forces 13 101 16 [3,1,0,6,11,13,8,10,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443905 : Forces 13 101 16 [3,1,15,6,11,13,8,10,0,5,7,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step443906 : Forces 13 101 16 [3,1,0,6,11,13,8,10,15,5,7,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step430883 : Forces 13 101 15 [3,1,0,6,11,13,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step443904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400754 : Forces 13 101 14 [3,1,0,6,11,13,8,10,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430883
  decide +kernel

theorem step400755 : Forces 13 101 14 [3,1,0,6,11,0,8,10,13,5,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step342757 : Forces 13 101 13 [3,1,0,6,11,0,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step400752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400753⟩, True.intro⟩, True.intro⟩, step400754⟩, True.intro⟩, True.intro⟩, step400755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246569 : Forces 13 101 12 [3,1,0,6,11,0,8,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342757
  decide +kernel

theorem step400756 : Forces 13 101 14 [3,1,0,6,0,11,8,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step400757 : Forces 13 101 14 [3,1,13,6,0,11,8,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400758 : Forces 13 101 14 [3,1,0,6,13,11,8,10,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step400759 : Forces 13 101 14 [3,1,0,6,0,11,8,10,13,5,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step342758 : Forces 13 101 13 [3,1,0,6,0,11,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step400756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400757⟩, True.intro⟩, step400758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246570 : Forces 13 101 12 [3,1,0,6,0,11,8,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342758
  decide +kernel

theorem step246571 : Forces 13 101 12 [3,1,0,6,0,0,8,10,11,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step161444 : Forces 13 101 11 [3,1,0,6,0,0,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step246567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246568⟩, True.intro⟩, step246569⟩, step246570⟩, True.intro⟩, True.intro⟩, step246571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161445 : Forces 13 101 11 [3,1,0,6,0,0,8,0,10,5,7,2] [] Required := by
  refine priced 10002 [(833,p 0x54941c89e314824418820c2),(834,p 0x54941c79e314824418820c2),(833,p 0x84206962948)] ?_
  decide +kernel

theorem step96476 : Forces 13 101 10 [3,1,0,6,0,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step161440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161441⟩, True.intro⟩, step161442⟩, step161443⟩, True.intro⟩, step161444⟩, step161445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47039 : Forces 13 101 9 [3,1,0,6,0,0,8,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step96476
  decide +kernel

theorem step161446 : Forces 13 101 11 [3,1,0,6,0,0,0,8,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step161447 : Forces 13 101 11 [3,1,10,6,0,0,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step246572 : Forces 13 101 12 [3,1,0,6,10,0,0,8,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step246573 : Forces 13 101 12 [3,1,11,6,10,0,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400760 : Forces 13 101 14 [3,1,0,6,10,11,0,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step400761 : Forces 13 101 14 [3,1,13,6,10,11,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400762 : Forces 13 101 14 [3,1,0,6,10,11,13,8,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step400763 : Forces 13 101 14 [3,1,0,6,10,11,0,8,13,5,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step342759 : Forces 13 101 13 [3,1,0,6,10,11,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step400760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400762⟩, True.intro⟩, step400763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246574 : Forces 13 101 12 [3,1,0,6,10,11,0,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342759
  decide +kernel

theorem step400764 : Forces 13 101 14 [3,1,0,6,10,0,11,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400765 : Forces 13 101 14 [3,1,13,6,10,0,11,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443907 : Forces 13 101 16 [3,1,0,6,10,13,11,8,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443908 : Forces 13 101 16 [3,1,15,6,10,13,11,8,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step443909 : Forces 13 101 16 [3,1,0,6,10,13,11,8,15,5,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step430884 : Forces 13 101 15 [3,1,0,6,10,13,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step443907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400766 : Forces 13 101 14 [3,1,0,6,10,13,11,8,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430884
  decide +kernel

theorem step400767 : Forces 13 101 14 [3,1,0,6,10,0,11,8,13,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x44731431882c518828c2),(3,p 0x318c)] ?_
  decide +kernel

theorem step342760 : Forces 13 101 13 [3,1,0,6,10,0,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step400764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400765⟩, True.intro⟩, True.intro⟩, step400766⟩, True.intro⟩, True.intro⟩, step400767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246575 : Forces 13 101 12 [3,1,0,6,10,0,11,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342760
  decide +kernel

theorem step246576 : Forces 13 101 12 [3,1,0,6,10,0,0,8,11,5,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161448 : Forces 13 101 11 [3,1,0,6,10,0,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step246572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246573⟩, True.intro⟩, True.intro⟩, step246574⟩, step246575⟩, True.intro⟩, step246576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246577 : Forces 13 101 12 [3,1,0,6,0,10,0,8,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246578 : Forces 13 101 12 [3,1,11,6,0,10,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400768 : Forces 13 101 14 [3,1,0,6,11,10,0,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step400769 : Forces 13 101 14 [3,1,13,6,11,10,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400770 : Forces 13 101 14 [3,1,0,6,11,10,13,8,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step400771 : Forces 13 101 14 [3,1,0,6,11,10,0,8,13,5,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step342761 : Forces 13 101 13 [3,1,0,6,11,10,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step400768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400770⟩, True.intro⟩, step400771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246579 : Forces 13 101 12 [3,1,0,6,11,10,0,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342761
  decide +kernel

theorem step400772 : Forces 13 101 14 [3,1,0,6,0,10,11,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step400773 : Forces 13 101 14 [3,1,13,6,0,10,11,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400774 : Forces 13 101 14 [3,1,0,6,13,10,11,8,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step400775 : Forces 13 101 14 [3,1,0,6,0,10,11,8,13,5,7,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step342762 : Forces 13 101 13 [3,1,0,6,0,10,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step400772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400773⟩, True.intro⟩, step400774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246580 : Forces 13 101 12 [3,1,0,6,0,10,11,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342762
  decide +kernel

theorem step246581 : Forces 13 101 12 [3,1,0,6,0,10,0,8,11,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161449 : Forces 13 101 11 [3,1,0,6,0,10,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step246577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246578⟩, True.intro⟩, step246579⟩, True.intro⟩, step246580⟩, True.intro⟩, step246581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246582 : Forces 13 101 12 [3,1,0,6,0,0,10,8,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step246583 : Forces 13 101 12 [3,1,11,6,0,0,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400776 : Forces 13 101 14 [3,1,0,6,11,0,10,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400777 : Forces 13 101 14 [3,1,13,6,11,0,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443910 : Forces 13 101 16 [3,1,0,6,11,13,10,8,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443911 : Forces 13 101 16 [3,1,15,6,11,13,10,8,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x5252),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step443912 : Forces 13 101 16 [3,1,0,6,11,13,10,8,15,5,7,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step430885 : Forces 13 101 15 [3,1,0,6,11,13,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step443910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400778 : Forces 13 101 14 [3,1,0,6,11,13,10,8,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430885
  decide +kernel

theorem step400779 : Forces 13 101 14 [3,1,0,6,11,0,10,8,13,5,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step342763 : Forces 13 101 13 [3,1,0,6,11,0,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step400776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400777⟩, True.intro⟩, True.intro⟩, step400778⟩, True.intro⟩, True.intro⟩, step400779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246584 : Forces 13 101 12 [3,1,0,6,11,0,10,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342763
  decide +kernel

theorem step400780 : Forces 13 101 14 [3,1,0,6,0,11,10,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step400781 : Forces 13 101 14 [3,1,13,6,0,11,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443913 : Forces 13 101 16 [3,1,0,6,13,11,10,8,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443914 : Forces 13 101 16 [3,1,15,6,13,11,10,8,0,5,7,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step443915 : Forces 13 101 16 [3,1,0,6,13,11,10,8,15,5,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step430886 : Forces 13 101 15 [3,1,0,6,13,11,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step443913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400782 : Forces 13 101 14 [3,1,0,6,13,11,10,8,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430886
  decide +kernel

theorem step400783 : Forces 13 101 14 [3,1,0,6,0,11,10,8,13,5,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step342764 : Forces 13 101 13 [3,1,0,6,0,11,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step400780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400781⟩, True.intro⟩, step400782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246585 : Forces 13 101 12 [3,1,0,6,0,11,10,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342764
  decide +kernel

theorem step246586 : Forces 13 101 12 [3,1,0,6,0,0,10,8,11,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step161450 : Forces 13 101 11 [3,1,0,6,0,0,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step246582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246583⟩, True.intro⟩, step246584⟩, step246585⟩, True.intro⟩, True.intro⟩, step246586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161451 : Forces 13 101 11 [3,1,0,6,0,0,0,8,10,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step96477 : Forces 13 101 10 [3,1,0,6,0,0,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step161446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161447⟩, True.intro⟩, step161448⟩, step161449⟩, step161450⟩, True.intro⟩, step161451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47040 : Forces 13 101 9 [3,1,0,6,0,0,0,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step96477
  decide +kernel

theorem step47041 : Forces 13 101 9 [3,1,0,6,0,0,0,0,8,5,7,2] [] Required := by
  refine priced 9998 [(370,p 0xcaa89e39482c518828c2),(741,p 0xba689e394824418820c2),(370,p 0xaa279a314824418820c2),(741,p 0x79a294a)] ?_
  decide +kernel

theorem step20514 : Forces 13 101 8 [3,1,0,6,0,0,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step47035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47036⟩, True.intro⟩, step47037⟩, step47038⟩, step47039⟩, step47040⟩, step47041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20515 : Forces 13 101 8 [3,1,0,0,6,0,0,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step20516 : Forces 13 101 8 [3,1,7,0,6,0,0,0,0,5,0,2] [] Required := by
  refine priced 10003 [(1053,p 0xc98b51955544831468a41852082902),(526,p 0xc98b51544f3463142108),(526,p 0xc5ac9a279a318a),(527,p 0xb5ac89e318c)] ?_
  decide +kernel

end Pure13L101
