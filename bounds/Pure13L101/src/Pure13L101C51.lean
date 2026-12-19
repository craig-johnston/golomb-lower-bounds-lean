import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22732 : Forces 13 101 9 [1,2,0,0,0,7,0,5,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22733 : Forces 13 101 9 [1,2,8,0,0,7,0,5,0,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step51137 : Forces 13 101 10 [1,2,0,8,0,7,0,5,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51138 : Forces 13 101 10 [1,2,9,8,0,7,0,5,0,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step51139 : Forces 13 101 10 [1,2,0,8,9,7,0,5,0,0,4,6] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step166430 : Forces 13 101 12 [1,2,0,8,0,7,9,5,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166431 : Forces 13 101 12 [1,2,11,8,0,7,9,5,0,0,4,6] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step166432 : Forces 13 101 12 [1,2,0,8,11,7,9,5,0,0,4,6] [] Required := by
  refine priced 12 [(1,p 0x32c98940b49c4a4c34618830c2)] ?_
  decide +kernel

theorem step166433 : Forces 13 101 12 [1,2,0,8,0,7,9,5,11,0,4,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step166434 : Forces 13 101 12 [1,2,0,8,0,7,9,5,0,11,4,6] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step101388 : Forces 13 101 11 [1,2,0,8,0,7,9,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step166430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166431⟩, True.intro⟩, step166432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166433⟩, step166434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51140 : Forces 13 101 10 [1,2,0,8,0,7,9,5,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101388
  decide +kernel

theorem step51141 : Forces 13 101 10 [1,2,0,8,0,7,0,5,9,0,4,6] [] Required := by
  refine priced 10000 [(769,p 0x19314918a41524e622394834518828c2),(385,p 0x192d4914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step166435 : Forces 13 101 12 [1,2,0,8,0,7,0,5,0,9,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166436 : Forces 13 101 12 [1,2,11,8,0,7,0,5,0,9,4,6] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step166437 : Forces 13 101 12 [1,2,0,8,11,7,0,5,0,9,4,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step253518 : Forces 13 101 13 [1,2,0,8,0,7,11,5,0,9,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253519 : Forces 13 101 13 [1,2,12,8,0,7,11,5,0,9,4,6] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step253520 : Forces 13 101 13 [1,2,0,8,12,7,11,5,0,9,4,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step253521 : Forces 13 101 13 [1,2,0,8,0,7,11,5,12,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step166438 : Forces 13 101 12 [1,2,0,8,0,7,11,5,0,9,4,6] [] Required := by
  refine splitGap ?_ step253518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253519⟩, True.intro⟩, step253520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166439 : Forces 13 101 12 [1,2,0,8,0,7,0,5,11,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101389 : Forces 13 101 11 [1,2,0,8,0,7,0,5,0,9,4,6] [] Required := by
  refine splitGap ?_ step166435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166436⟩, True.intro⟩, step166437⟩, True.intro⟩, step166438⟩, True.intro⟩, step166439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51142 : Forces 13 101 10 [1,2,0,8,0,7,0,5,0,9,4,6] [] Required := by
  refine advance 10 12 ?_ step101389
  decide +kernel

theorem step22734 : Forces 13 101 9 [1,2,0,8,0,7,0,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step51137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51138⟩, True.intro⟩, step51139⟩, True.intro⟩, step51140⟩, True.intro⟩, step51141⟩, step51142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51143 : Forces 13 101 10 [1,2,0,0,8,7,0,5,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step51144 : Forces 13 101 10 [1,2,9,0,8,7,0,5,0,0,4,6] [] Required := by
  refine priced 10002 [(488,p 0x1964b4a0992730939478c41862083102),(1219,p 0xca64a504473982908),(1220,p 0x2e992940739c2108),(244,p 0x94a439ce)] ?_
  decide +kernel

theorem step51145 : Forces 13 101 10 [1,2,0,9,8,7,0,5,0,0,4,6] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step51146 : Forces 13 101 10 [1,2,0,0,8,7,9,5,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step51147 : Forces 13 101 10 [1,2,0,0,8,7,0,5,9,0,4,6] [] Required := by
  refine priced 9997 [(317,p 0x19314918a41724e612728f34618830c2),(477,p 0x19314918a41524e612728d2c518828c2),(158,p 0x19314918a41324e610728d2c518828c2),(159,p 0x2d4a0e73891c318818c2)] ?_
  decide +kernel

theorem step166440 : Forces 13 101 12 [1,2,0,0,8,7,0,5,0,9,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step166441 : Forces 13 101 12 [1,2,11,0,8,7,0,5,0,9,4,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step166442 : Forces 13 101 12 [1,2,0,11,8,7,0,5,0,9,4,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step253522 : Forces 13 101 13 [1,2,0,0,8,7,11,5,0,9,4,6] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step253523 : Forces 13 101 13 [1,2,12,0,8,7,11,5,0,9,4,6] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step404141 : Forces 13 101 15 [1,2,0,12,8,7,11,5,0,9,4,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404142 : Forces 13 101 15 [1,2,14,12,8,7,11,5,0,9,4,6] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step404143 : Forces 13 101 15 [1,2,0,12,8,7,11,5,14,9,4,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step349410 : Forces 13 101 14 [1,2,0,12,8,7,11,5,0,9,4,6] [] Required := by
  refine splitGap ?_ step404141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253524 : Forces 13 101 13 [1,2,0,12,8,7,11,5,0,9,4,6] [] Required := by
  refine advance 9 11 ?_ step349410
  decide +kernel

theorem step253525 : Forces 13 101 13 [1,2,0,0,8,7,11,5,12,9,4,6] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step166443 : Forces 13 101 12 [1,2,0,0,8,7,11,5,0,9,4,6] [] Required := by
  refine splitGap ?_ step253522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253523⟩, step253524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166444 : Forces 13 101 12 [1,2,0,0,8,7,0,5,11,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step101390 : Forces 13 101 11 [1,2,0,0,8,7,0,5,0,9,4,6] [] Required := by
  refine splitGap ?_ step166440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166441⟩, step166442⟩, True.intro⟩, True.intro⟩, step166443⟩, True.intro⟩, step166444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51148 : Forces 13 101 10 [1,2,0,0,8,7,0,5,0,9,4,6] [] Required := by
  refine advance 10 12 ?_ step101390
  decide +kernel

theorem step22735 : Forces 13 101 9 [1,2,0,0,8,7,0,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step51143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51144⟩, step51145⟩, True.intro⟩, True.intro⟩, step51146⟩, True.intro⟩, step51147⟩, step51148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51149 : Forces 13 101 10 [1,2,0,0,0,7,8,5,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step51150 : Forces 13 101 10 [1,2,9,0,0,7,8,5,0,0,4,6] [] Required := by
  refine priced 10001 [(1429,p 0x195494a04a4e25261e58841842082102),(1428,p 0x65325281a2908)] ?_
  decide +kernel

theorem step166445 : Forces 13 101 12 [1,2,0,9,0,7,8,5,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166446 : Forces 13 101 12 [1,2,11,9,0,7,8,5,0,0,4,6] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step166447 : Forces 13 101 12 [1,2,0,9,11,7,8,5,0,0,4,6] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step166448 : Forces 13 101 12 [1,2,0,9,0,7,8,5,11,0,4,6] [] Required := by
  refine priced 99 [(1,p 0xc98a48c520628e2d462649483c718838c2),(5,p 0x3262922d4822394824418820c2),(9,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step166449 : Forces 13 101 12 [1,2,0,9,0,7,8,5,0,11,4,6] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101391 : Forces 13 101 11 [1,2,0,9,0,7,8,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step166445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166446⟩, True.intro⟩, step166447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166448⟩, step166449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51151 : Forces 13 101 10 [1,2,0,9,0,7,8,5,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101391
  decide +kernel

theorem step51152 : Forces 13 101 10 [1,2,0,0,9,7,8,5,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step51153 : Forces 13 101 10 [1,2,0,0,0,7,8,5,9,0,4,6] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step51154 : Forces 13 101 10 [1,2,0,0,0,7,8,5,0,9,4,6] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step22736 : Forces 13 101 9 [1,2,0,0,0,7,8,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step51149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51150⟩, step51151⟩, step51152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51153⟩, step51154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22737 : Forces 13 101 9 [1,2,0,0,0,7,0,5,8,0,4,6] [] Required := by
  refine priced 10001 [(133,p 0x32629231482e51cc4d134618830c2),(534,p 0x32629231482a49cc44d2c518828c2),(266,p 0x3262922d482649cc44d2c518828c2),(134,p 0x325a9229482649cc3cd24418820c2),(133,p 0xa52841ce2c91c318818c2)] ?_
  decide +kernel

theorem step51155 : Forces 13 101 10 [1,2,0,0,0,7,0,5,0,8,4,6] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step51156 : Forces 13 101 10 [1,2,9,0,0,7,0,5,0,8,4,6] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step166450 : Forces 13 101 12 [1,2,0,9,0,7,0,5,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166451 : Forces 13 101 12 [1,2,11,9,0,7,0,5,0,8,4,6] [] Required := by
  refine priced 3 [(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step166452 : Forces 13 101 12 [1,2,0,9,11,7,0,5,0,8,4,6] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step166453 : Forces 13 101 12 [1,2,0,9,0,7,11,5,0,8,4,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step166454 : Forces 13 101 12 [1,2,0,9,0,7,0,5,11,8,4,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101392 : Forces 13 101 11 [1,2,0,9,0,7,0,5,0,8,4,6] [] Required := by
  refine splitGap ?_ step166450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166451⟩, True.intro⟩, step166452⟩, True.intro⟩, step166453⟩, True.intro⟩, step166454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51157 : Forces 13 101 10 [1,2,0,9,0,7,0,5,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101392
  decide +kernel

theorem step166455 : Forces 13 101 12 [1,2,0,0,9,7,0,5,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step166456 : Forces 13 101 12 [1,2,11,0,9,7,0,5,0,8,4,6] [] Required := by
  refine priced 10000 [(769,p 0x64c4a0990730839468a41852082902),(1539,p 0x264a504473982908)] ?_
  decide +kernel

theorem step349411 : Forces 13 101 14 [1,2,0,11,9,7,0,5,0,8,4,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349412 : Forces 13 101 14 [1,2,13,11,9,7,0,5,0,8,4,6] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step349413 : Forces 13 101 14 [1,2,0,11,9,7,13,5,0,8,4,6] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step349414 : Forces 13 101 14 [1,2,0,11,9,7,0,5,13,8,4,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step253526 : Forces 13 101 13 [1,2,0,11,9,7,0,5,0,8,4,6] [] Required := by
  refine splitGap ?_ step349411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349413⟩, True.intro⟩, step349414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166457 : Forces 13 101 12 [1,2,0,11,9,7,0,5,0,8,4,6] [] Required := by
  refine advance 9 11 ?_ step253526
  decide +kernel

theorem step166458 : Forces 13 101 12 [1,2,0,0,9,7,11,5,0,8,4,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step166459 : Forces 13 101 12 [1,2,0,0,9,7,0,5,11,8,4,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step101393 : Forces 13 101 11 [1,2,0,0,9,7,0,5,0,8,4,6] [] Required := by
  refine splitGap ?_ step166455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166456⟩, step166457⟩, True.intro⟩, True.intro⟩, step166458⟩, True.intro⟩, step166459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51158 : Forces 13 101 10 [1,2,0,0,9,7,0,5,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101393
  decide +kernel

theorem step51159 : Forces 13 101 10 [1,2,0,0,0,7,9,5,0,8,4,6] [] Required := by
  refine priced 10000 [(3333,p 0x2a4a5034b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step51160 : Forces 13 101 10 [1,2,0,0,0,7,0,5,9,8,4,6] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22738 : Forces 13 101 9 [1,2,0,0,0,7,0,5,0,8,4,6] [] Required := by
  refine splitGap ?_ step51155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51156⟩, step51157⟩, step51158⟩, True.intro⟩, step51159⟩, True.intro⟩, step51160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10601 : Forces 13 101 8 [1,2,0,0,0,7,0,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step22732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22733⟩, step22734⟩, step22735⟩, True.intro⟩, step22736⟩, True.intro⟩, step22737⟩, step22738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22739 : Forces 13 101 9 [1,2,0,0,0,0,7,5,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step22740 : Forces 13 101 9 [1,2,8,0,0,0,7,5,0,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step51161 : Forces 13 101 10 [1,2,0,8,0,0,7,5,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step51162 : Forces 13 101 10 [1,2,9,8,0,0,7,5,0,0,4,6] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step51163 : Forces 13 101 10 [1,2,0,8,9,0,7,5,0,0,4,6] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step166460 : Forces 13 101 12 [1,2,0,8,0,9,7,5,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166461 : Forces 13 101 12 [1,2,11,8,0,9,7,5,0,0,4,6] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step166462 : Forces 13 101 12 [1,2,0,8,11,9,7,5,0,0,4,6] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c4a4c2c518828c2),(417,p 0x195494a04a4e24418820c2),(833,p 0x5294)] ?_
  decide +kernel

theorem step166463 : Forces 13 101 12 [1,2,0,8,0,9,7,5,11,0,4,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step166464 : Forces 13 101 12 [1,2,0,8,0,9,7,5,0,11,4,6] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step101394 : Forces 13 101 11 [1,2,0,8,0,9,7,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step166460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166461⟩, True.intro⟩, step166462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166463⟩, step166464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51164 : Forces 13 101 10 [1,2,0,8,0,9,7,5,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101394
  decide +kernel

theorem step51165 : Forces 13 101 10 [1,2,0,8,0,0,7,5,9,0,4,6] [] Required := by
  refine priced 10002 [(529,p 0x19314918a40b51c9a239482c518828c2),(265,p 0x19314914a40a51c9a239482c518828c2),(158,p 0x64b52499e314824418820c2),(159,p 0x64a52499e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step166465 : Forces 13 101 12 [1,2,0,8,0,0,7,5,0,9,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step166466 : Forces 13 101 12 [1,2,11,8,0,0,7,5,0,9,4,6] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step166467 : Forces 13 101 12 [1,2,0,8,11,0,7,5,0,9,4,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step404144 : Forces 13 101 15 [1,2,0,8,0,11,7,5,0,9,4,6] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step404145 : Forces 13 101 15 [1,2,14,8,0,11,7,5,0,9,4,6] [] Required := by
  refine priced 4 [(1,p 0x1325281a2948),(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step432278 : Forces 13 101 16 [1,2,0,8,14,11,7,5,0,9,4,6] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432279 : Forces 13 101 16 [1,2,15,8,14,11,7,5,0,9,4,6] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step432280 : Forces 13 101 16 [1,2,0,8,14,11,7,5,15,9,4,6] [] Required := by
  refine collision 3 6 7 11 33 ?_
  decide +kernel

theorem step404146 : Forces 13 101 15 [1,2,0,8,14,11,7,5,0,9,4,6] [] Required := by
  refine splitGap ?_ step432278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404147 : Forces 13 101 15 [1,2,0,8,0,11,7,5,14,9,4,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step349415 : Forces 13 101 14 [1,2,0,8,0,11,7,5,0,9,4,6] [] Required := by
  refine splitGap ?_ step404144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404145⟩, True.intro⟩, step404146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253527 : Forces 13 101 13 [1,2,0,8,0,11,7,5,0,9,4,6] [] Required := by
  refine advance 9 11 ?_ step349415
  decide +kernel

theorem step166468 : Forces 13 101 12 [1,2,0,8,0,11,7,5,0,9,4,6] [] Required := by
  refine advance 6 8 ?_ step253527
  decide +kernel

theorem step166469 : Forces 13 101 12 [1,2,0,8,0,0,7,5,11,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step101395 : Forces 13 101 11 [1,2,0,8,0,0,7,5,0,9,4,6] [] Required := by
  refine splitGap ?_ step166465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166466⟩, True.intro⟩, step166467⟩, step166468⟩, True.intro⟩, True.intro⟩, step166469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51166 : Forces 13 101 10 [1,2,0,8,0,0,7,5,0,9,4,6] [] Required := by
  refine advance 10 12 ?_ step101395
  decide +kernel

theorem step22741 : Forces 13 101 9 [1,2,0,8,0,0,7,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step51161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51162⟩, True.intro⟩, step51163⟩, step51164⟩, True.intro⟩, True.intro⟩, step51165⟩, step51166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51167 : Forces 13 101 10 [1,2,0,0,8,0,7,5,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step51168 : Forces 13 101 10 [1,2,9,0,8,0,7,5,0,0,4,6] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step51169 : Forces 13 101 10 [1,2,0,9,8,0,7,5,0,0,4,6] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step51170 : Forces 13 101 10 [1,2,0,0,8,9,7,5,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step51171 : Forces 13 101 10 [1,2,0,0,8,0,7,5,9,0,4,6] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step166470 : Forces 13 101 12 [1,2,0,0,8,0,7,5,0,9,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step166471 : Forces 13 101 12 [1,2,11,0,8,0,7,5,0,9,4,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step166472 : Forces 13 101 12 [1,2,0,11,8,0,7,5,0,9,4,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step166473 : Forces 13 101 12 [1,2,0,0,8,11,7,5,0,9,4,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step166474 : Forces 13 101 12 [1,2,0,0,8,0,7,5,11,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step101396 : Forces 13 101 11 [1,2,0,0,8,0,7,5,0,9,4,6] [] Required := by
  refine splitGap ?_ step166470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166471⟩, step166472⟩, True.intro⟩, step166473⟩, True.intro⟩, True.intro⟩, step166474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51172 : Forces 13 101 10 [1,2,0,0,8,0,7,5,0,9,4,6] [] Required := by
  refine advance 10 12 ?_ step101396
  decide +kernel

theorem step22742 : Forces 13 101 9 [1,2,0,0,8,0,7,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step51167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51168⟩, step51169⟩, True.intro⟩, step51170⟩, True.intro⟩, True.intro⟩, step51171⟩, step51172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51173 : Forces 13 101 10 [1,2,0,0,0,8,7,5,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step51174 : Forces 13 101 10 [1,2,9,0,0,8,7,5,0,0,4,6] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step166475 : Forces 13 101 12 [1,2,0,9,0,8,7,5,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166476 : Forces 13 101 12 [1,2,11,9,0,8,7,5,0,0,4,6] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step166477 : Forces 13 101 12 [1,2,0,9,11,8,7,5,0,0,4,6] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step166478 : Forces 13 101 12 [1,2,0,9,0,8,7,5,11,0,4,6] [] Required := by
  refine priced 99 [(1,p 0xc98a48c520628e2d462649483c718838c2),(5,p 0x3262922d4822394824418820c2),(9,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step166479 : Forces 13 101 12 [1,2,0,9,0,8,7,5,0,11,4,6] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101397 : Forces 13 101 11 [1,2,0,9,0,8,7,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step166475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166476⟩, True.intro⟩, step166477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166478⟩, step166479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51175 : Forces 13 101 10 [1,2,0,9,0,8,7,5,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101397
  decide +kernel

theorem step51176 : Forces 13 101 10 [1,2,0,0,9,8,7,5,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step51177 : Forces 13 101 10 [1,2,0,0,0,8,7,5,9,0,4,6] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step51178 : Forces 13 101 10 [1,2,0,0,0,8,7,5,0,9,4,6] [] Required := by
  refine priced 10000 [(3333,p 0x2a4a5034b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step22743 : Forces 13 101 9 [1,2,0,0,0,8,7,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step51173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51174⟩, step51175⟩, step51176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51177⟩, step51178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22744 : Forces 13 101 9 [1,2,0,0,0,0,7,5,8,0,4,6] [] Required := by
  refine priced 9999 [(625,p 0x326292314816a3934d12c518828c2),(208,p 0x326292314816a3933cd2c518828c2),(834,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step22745 : Forces 13 101 9 [1,2,0,0,0,0,7,5,0,8,4,6] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step10602 : Forces 13 101 8 [1,2,0,0,0,0,7,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step22739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22740⟩, step22741⟩, step22742⟩, step22743⟩, True.intro⟩, True.intro⟩, step22744⟩, step22745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10603 : Forces 13 101 8 [1,2,0,0,0,0,0,5,7,0,4,6] [] Required := by
  refine priced 9999 [(123,p 0x64c52462906554d134618830c2),(741,p 0x64c52462904d344d2c518828c2),(124,p 0x64c5245a904d344d24418820c2),(123,p 0x64b52452904d33cd24418820c2),(124,p 0x44f2c91c318818c2)] ?_
  decide +kernel

theorem step22746 : Forces 13 101 9 [1,2,0,0,0,0,0,5,0,7,4,6] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step22747 : Forces 13 101 9 [1,2,8,0,0,0,0,5,0,7,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step51179 : Forces 13 101 10 [1,2,0,8,0,0,0,5,0,7,4,6] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step51180 : Forces 13 101 10 [1,2,9,8,0,0,0,5,0,7,4,6] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step51181 : Forces 13 101 10 [1,2,0,8,9,0,0,5,0,7,4,6] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step51182 : Forces 13 101 10 [1,2,0,8,0,9,0,5,0,7,4,6] [] Required := by
  refine priced 10003 [(556,p 0xc96941320e61e314824418820c2),(1111,p 0xb94941120e61a314824418820c2),(2222,p 0x739c294a),(555,p 0x294a)] ?_
  decide +kernel

theorem step253528 : Forces 13 101 13 [1,2,0,8,0,0,9,5,0,7,4,6] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step253529 : Forces 13 101 13 [1,2,12,8,0,0,9,5,0,7,4,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step349416 : Forces 13 101 14 [1,2,0,8,12,0,9,5,0,7,4,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349417 : Forces 13 101 14 [1,2,13,8,12,0,9,5,0,7,4,6] [] Required := by
  refine priced 9997 [(937,p 0x64c4a0524e4483143988),(313,p 0xa4a4398c),(1875,p 0x318c)] ?_
  decide +kernel

theorem step432281 : Forces 13 101 16 [1,2,0,8,12,13,9,5,0,7,4,6] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432282 : Forces 13 101 16 [1,2,15,8,12,13,9,5,0,7,4,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432283 : Forces 13 101 16 [1,2,0,8,12,13,9,5,15,7,4,6] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step404148 : Forces 13 101 15 [1,2,0,8,12,13,9,5,0,7,4,6] [] Required := by
  refine splitGap ?_ step432281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349418 : Forces 13 101 14 [1,2,0,8,12,13,9,5,0,7,4,6] [] Required := by
  refine advance 6 8 ?_ step404148
  decide +kernel

theorem step349419 : Forces 13 101 14 [1,2,0,8,12,0,9,5,13,7,4,6] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step253530 : Forces 13 101 13 [1,2,0,8,12,0,9,5,0,7,4,6] [] Required := by
  refine splitGap ?_ step349416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349417⟩, True.intro⟩, True.intro⟩, step349418⟩, True.intro⟩, True.intro⟩, step349419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253531 : Forces 13 101 13 [1,2,0,8,0,12,9,5,0,7,4,6] [] Required := by
  refine priced 9996 [(370,p 0x64c4a05a4e25262239482c518828c2),(1111,p 0x1729281a294824418820c2)] ?_
  decide +kernel

theorem step253532 : Forces 13 101 13 [1,2,0,8,0,0,9,5,12,7,4,6] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step166480 : Forces 13 101 12 [1,2,0,8,0,0,9,5,0,7,4,6] [] Required := by
  refine splitGap ?_ step253528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253529⟩, True.intro⟩, step253530⟩, step253531⟩, True.intro⟩, True.intro⟩, step253532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101398 : Forces 13 101 11 [1,2,0,8,0,0,9,5,0,7,4,6] [] Required := by
  refine advance 9 11 ?_ step166480
  decide +kernel

theorem step51183 : Forces 13 101 10 [1,2,0,8,0,0,9,5,0,7,4,6] [] Required := by
  refine advance 10 12 ?_ step101398
  decide +kernel

theorem step51184 : Forces 13 101 10 [1,2,0,8,0,0,0,5,9,7,4,6] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step22748 : Forces 13 101 9 [1,2,0,8,0,0,0,5,0,7,4,6] [] Required := by
  refine splitGap ?_ step51179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51180⟩, True.intro⟩, step51181⟩, step51182⟩, step51183⟩, True.intro⟩, step51184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51185 : Forces 13 101 10 [1,2,0,0,8,0,0,5,0,7,4,6] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step51186 : Forces 13 101 10 [1,2,9,0,8,0,0,5,0,7,4,6] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step51187 : Forces 13 101 10 [1,2,0,9,8,0,0,5,0,7,4,6] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step51188 : Forces 13 101 10 [1,2,0,0,8,9,0,5,0,7,4,6] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step253533 : Forces 13 101 13 [1,2,0,0,8,0,9,5,0,7,4,6] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step253534 : Forces 13 101 13 [1,2,12,0,8,0,9,5,0,7,4,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step349420 : Forces 13 101 14 [1,2,0,12,8,0,9,5,0,7,4,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349421 : Forces 13 101 14 [1,2,13,12,8,0,9,5,0,7,4,6] [] Required := by
  refine priced 9997 [(937,p 0x64c4a0524e4483143988),(313,p 0xa4a4398c),(1875,p 0x318c)] ?_
  decide +kernel

theorem step432284 : Forces 13 101 16 [1,2,0,12,8,13,9,5,0,7,4,6] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432285 : Forces 13 101 16 [1,2,15,12,8,13,9,5,0,7,4,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432286 : Forces 13 101 16 [1,2,0,12,8,13,9,5,15,7,4,6] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step404149 : Forces 13 101 15 [1,2,0,12,8,13,9,5,0,7,4,6] [] Required := by
  refine splitGap ?_ step432284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349422 : Forces 13 101 14 [1,2,0,12,8,13,9,5,0,7,4,6] [] Required := by
  refine advance 6 8 ?_ step404149
  decide +kernel

theorem step349423 : Forces 13 101 14 [1,2,0,12,8,0,9,5,13,7,4,6] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step253535 : Forces 13 101 13 [1,2,0,12,8,0,9,5,0,7,4,6] [] Required := by
  refine splitGap ?_ step349420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349421⟩, True.intro⟩, True.intro⟩, step349422⟩, True.intro⟩, True.intro⟩, step349423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253536 : Forces 13 101 13 [1,2,0,0,8,12,9,5,0,7,4,6] [] Required := by
  refine priced 5002 [(278,p 0x3262502d2712930f2c518828c2),(833,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step253537 : Forces 13 101 13 [1,2,0,0,8,0,9,5,12,7,4,6] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step166481 : Forces 13 101 12 [1,2,0,0,8,0,9,5,0,7,4,6] [] Required := by
  refine splitGap ?_ step253533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253534⟩, step253535⟩, True.intro⟩, step253536⟩, True.intro⟩, True.intro⟩, step253537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101399 : Forces 13 101 11 [1,2,0,0,8,0,9,5,0,7,4,6] [] Required := by
  refine advance 9 11 ?_ step166481
  decide +kernel

theorem step51189 : Forces 13 101 10 [1,2,0,0,8,0,9,5,0,7,4,6] [] Required := by
  refine advance 10 12 ?_ step101399
  decide +kernel

theorem step51190 : Forces 13 101 10 [1,2,0,0,8,0,0,5,9,7,4,6] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step22749 : Forces 13 101 9 [1,2,0,0,8,0,0,5,0,7,4,6] [] Required := by
  refine splitGap ?_ step51185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51186⟩, step51187⟩, True.intro⟩, step51188⟩, step51189⟩, True.intro⟩, step51190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51191 : Forces 13 101 10 [1,2,0,0,0,8,0,5,0,7,4,6] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step51192 : Forces 13 101 10 [1,2,9,0,0,8,0,5,0,7,4,6] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step253538 : Forces 13 101 13 [1,2,0,9,0,8,0,5,0,7,4,6] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step253539 : Forces 13 101 13 [1,2,12,9,0,8,0,5,0,7,4,6] [] Required := by
  refine priced 9 [(1,p 0xc94941120e61e3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step349424 : Forces 13 101 14 [1,2,0,9,12,8,0,5,0,7,4,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349425 : Forces 13 101 14 [1,2,13,9,12,8,0,5,0,7,4,6] [] Required := by
  refine priced 10001 [(769,p 0x325a5044839839ca),(1539,p 0x1525282241cc)] ?_
  decide +kernel

theorem step349426 : Forces 13 101 14 [1,2,0,9,12,8,13,5,0,7,4,6] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step349427 : Forces 13 101 14 [1,2,0,9,12,8,0,5,13,7,4,6] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step253540 : Forces 13 101 13 [1,2,0,9,12,8,0,5,0,7,4,6] [] Required := by
  refine splitGap ?_ step349424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349426⟩, True.intro⟩, step349427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253541 : Forces 13 101 13 [1,2,0,9,0,8,12,5,0,7,4,6] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step253542 : Forces 13 101 13 [1,2,0,9,0,8,0,5,12,7,4,6] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step166482 : Forces 13 101 12 [1,2,0,9,0,8,0,5,0,7,4,6] [] Required := by
  refine splitGap ?_ step253538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253539⟩, True.intro⟩, step253540⟩, True.intro⟩, step253541⟩, True.intro⟩, step253542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101400 : Forces 13 101 11 [1,2,0,9,0,8,0,5,0,7,4,6] [] Required := by
  refine advance 9 11 ?_ step166482
  decide +kernel

theorem step51193 : Forces 13 101 10 [1,2,0,9,0,8,0,5,0,7,4,6] [] Required := by
  refine advance 10 12 ?_ step101400
  decide +kernel

theorem step51194 : Forces 13 101 10 [1,2,0,0,9,8,0,5,0,7,4,6] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step51195 : Forces 13 101 10 [1,2,0,0,0,8,9,5,0,7,4,6] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step51196 : Forces 13 101 10 [1,2,0,0,0,8,0,5,9,7,4,6] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22750 : Forces 13 101 9 [1,2,0,0,0,8,0,5,0,7,4,6] [] Required := by
  refine splitGap ?_ step51191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51192⟩, step51193⟩, step51194⟩, True.intro⟩, step51195⟩, True.intro⟩, step51196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22751 : Forces 13 101 9 [1,2,0,0,0,0,8,5,0,7,4,6] [] Required := by
  refine priced 10003 [(741,p 0x19312816939344f2c518828c2),(370,p 0x12948f2cb1c318818c2),(741,p 0x12948f2c91c318818c2),(1111,p 0x6962108)] ?_
  decide +kernel

theorem step22752 : Forces 13 101 9 [1,2,0,0,0,0,0,5,8,7,4,6] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step10604 : Forces 13 101 8 [1,2,0,0,0,0,0,5,0,7,4,6] [] Required := by
  refine splitGap ?_ step22746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22747⟩, step22748⟩, step22749⟩, step22750⟩, step22751⟩, True.intro⟩, step22752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
