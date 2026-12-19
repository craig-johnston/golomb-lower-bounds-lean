import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45284 : Forces 13 101 9 [2,1,0,0,0,0,6,7,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step45285 : Forces 13 101 9 [2,1,8,0,0,0,6,7,0,5,0,4] [] Required := by
  refine priced 10001 [(192,p 0x64c5a8b94940949c8a268a41852082902),(1154,p 0x64c5a8b94940949c89e58841842082102),(192,p 0x64c5a8a94940949c89e58841842082102),(193,p 0xc98b50a4a489a58841842082102),(577,p 0xc96b5094a47962108)] ?_
  decide +kernel

theorem step93407 : Forces 13 101 10 [2,1,0,8,0,0,6,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step93408 : Forces 13 101 10 [2,1,9,8,0,0,6,7,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e55320a41051862883142),(104,p 0x3262d464c4a05a4e5531ca40e51862883142),(48,p 0x3262d464c4a05a4e5511ca40e51862883142),(19,p 0x3262d464c4a05a4e4511ca40e51852882942),(200,p 0x3262d464c4a05a4e45118a40c51852882942),(200,p 0x3262d464c4a0524e45118a40c51852882942),(19,p 0x3262d464b4a0524e45118a40c51852882942),(19,p 0x19316a325a5044f18a40a51852882942),(57,p 0x64c5a8c9694113c52902946),(38,p 0x64c5a8c9494113c52902946),(19,p 0x64c5a8a9494113452902946),(915,p 0x3262d429291e314a)] ?_
  decide +kernel

theorem step93409 : Forces 13 101 10 [2,1,0,8,9,0,6,7,0,5,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step156368 : Forces 13 101 11 [2,1,0,8,0,9,6,7,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step156369 : Forces 13 101 11 [2,1,10,8,0,9,6,7,0,5,0,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step156370 : Forces 13 101 11 [2,1,0,8,10,9,6,7,0,5,0,4] [] Required := by
  refine priced 10003 [(455,p 0x64c5a8c98940a49c4a4c2c518828c2),(227,p 0x3262d464a4a04a4e2c518820c2),(227,p 0x3262d464a4a04a4e24418820c2),(455,p 0x19316a2e4a5024418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step156371 : Forces 13 101 11 [2,1,0,8,0,9,6,7,10,5,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step156372 : Forces 13 101 11 [2,1,0,8,0,9,6,7,0,5,10,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step93410 : Forces 13 101 10 [2,1,0,8,0,9,6,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step156368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156369⟩, True.intro⟩, step156370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156371⟩, True.intro⟩, step156372⟩, True.intro⟩
  decide +kernel

theorem step93411 : Forces 13 101 10 [2,1,0,8,0,0,6,7,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step93412 : Forces 13 101 10 [2,1,0,8,0,0,6,7,0,5,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step45286 : Forces 13 101 9 [2,1,0,8,0,0,6,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step93407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93408⟩, True.intro⟩, step93409⟩, step93410⟩, True.intro⟩, True.intro⟩, step93411⟩, True.intro⟩, step93412⟩, True.intro⟩
  decide +kernel

theorem step93413 : Forces 13 101 10 [2,1,0,0,8,0,6,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step93414 : Forces 13 101 10 [2,1,9,0,8,0,6,7,0,5,0,4] [] Required := by
  refine priced 10003 [(1053,p 0x3262d464a4a0524e44831468a41852082902),(526,p 0x19316a2a4a503c63142108),(1053,p 0xb5ac318c),(526,p 0x5ad6)] ?_
  decide +kernel

theorem step93415 : Forces 13 101 10 [2,1,0,9,8,0,6,7,0,5,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step93416 : Forces 13 101 10 [2,1,0,0,8,9,6,7,0,5,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step93417 : Forces 13 101 10 [2,1,0,0,8,0,6,7,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step93418 : Forces 13 101 10 [2,1,0,0,8,0,6,7,0,5,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step45287 : Forces 13 101 9 [2,1,0,0,8,0,6,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step93413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93414⟩, step93415⟩, True.intro⟩, step93416⟩, True.intro⟩, True.intro⟩, step93417⟩, True.intro⟩, step93418⟩, True.intro⟩
  decide +kernel

theorem step93419 : Forces 13 101 10 [2,1,0,0,0,8,6,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step93420 : Forces 13 101 10 [2,1,9,0,0,8,6,7,0,5,0,4] [] Required := by
  refine priced 10001 [(89,p 0x3262d464c4a0624e2d262a89041882083902),(415,p 0x19316a2a525025271e58841842082102),(1069,p 0xc98b51529281e58841842082102),(415,p 0xc98b51529281e2108),(475,p 0x325ad425291a2108)] ?_
  decide +kernel

theorem step156373 : Forces 13 101 11 [2,1,0,9,0,8,6,7,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step156374 : Forces 13 101 11 [2,1,10,9,0,8,6,7,0,5,0,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step156375 : Forces 13 101 11 [2,1,0,9,10,8,6,7,0,5,0,4] [] Required := by
  refine priced 10003 [(455,p 0x64c5a8c98940a49c4a4c2c518828c2),(227,p 0x3262d464a4a04a4e2c518820c2),(227,p 0x3262d464a4a04a4e24418820c2),(455,p 0x19316a2e4a5024418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step156376 : Forces 13 101 11 [2,1,0,9,0,8,6,7,10,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step156377 : Forces 13 101 11 [2,1,0,9,0,8,6,7,0,5,10,4] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step93421 : Forces 13 101 10 [2,1,0,9,0,8,6,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step156373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156374⟩, True.intro⟩, step156375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156376⟩, True.intro⟩, step156377⟩, True.intro⟩
  decide +kernel

theorem step93422 : Forces 13 101 10 [2,1,0,0,9,8,6,7,0,5,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step93423 : Forces 13 101 10 [2,1,0,0,0,8,6,7,9,5,0,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step93424 : Forces 13 101 10 [2,1,0,0,0,8,6,7,0,5,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step45288 : Forces 13 101 9 [2,1,0,0,0,8,6,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step93419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93420⟩, step93421⟩, step93422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93423⟩, True.intro⟩, step93424⟩, True.intro⟩
  decide +kernel

theorem step45289 : Forces 13 101 9 [2,1,0,0,0,0,6,7,8,5,0,4] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step45290 : Forces 13 101 9 [2,1,0,0,0,0,6,7,0,5,8,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step20013 : Forces 13 101 8 [2,1,0,0,0,0,6,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step45284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45285⟩, step45286⟩, step45287⟩, step45288⟩, True.intro⟩, True.intro⟩, step45289⟩, True.intro⟩, step45290⟩, True.intro⟩
  decide +kernel

theorem step20014 : Forces 13 101 8 [2,1,0,0,0,0,6,0,7,5,0,4] [] Required := by
  refine priced 10002 [(143,p 0xc98b50c5a4c98839554f3c718838c2),(286,p 0xc98b50c5a4a9483913cd24418820c2),(714,p 0xc98b50c5a4a92838f3cd24418820c2),(286,p 0xc98b50c5a4a92838f3cd24418818c2),(142,p 0xc98b50c5a4a92838f3cb1c318818c2)] ?_
  decide +kernel

theorem step45291 : Forces 13 101 9 [2,1,0,0,0,0,6,0,0,5,7,4] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step45292 : Forces 13 101 9 [2,1,8,0,0,0,6,0,0,5,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step93425 : Forces 13 101 10 [2,1,0,8,0,0,6,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step93426 : Forces 13 101 10 [2,1,9,8,0,0,6,0,0,5,7,4] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step156378 : Forces 13 101 11 [2,1,0,8,9,0,6,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step156379 : Forces 13 101 11 [2,1,10,8,9,0,6,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156380 : Forces 13 101 11 [2,1,0,8,9,10,6,0,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step156381 : Forces 13 101 11 [2,1,0,8,9,0,6,10,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step156382 : Forces 13 101 11 [2,1,0,8,9,0,6,0,10,5,7,4] [] Required := by
  refine priced 10000 [(278,p 0x325a0e4c831439882c518828c2),(833,p 0x2e520e44731439882c518828c2),(1667,p 0x318c)] ?_
  decide +kernel

theorem step93427 : Forces 13 101 10 [2,1,0,8,9,0,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step156378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156379⟩, True.intro⟩, True.intro⟩, step156380⟩, True.intro⟩, step156381⟩, step156382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156383 : Forces 13 101 11 [2,1,0,8,0,9,6,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step156384 : Forces 13 101 11 [2,1,10,8,0,9,6,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396054 : Forces 13 101 14 [2,1,0,8,10,9,6,0,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step396055 : Forces 13 101 14 [2,1,13,8,10,9,6,0,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396056 : Forces 13 101 14 [2,1,0,8,10,9,6,13,0,5,7,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step396057 : Forces 13 101 14 [2,1,0,8,10,9,6,0,13,5,7,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step333395 : Forces 13 101 13 [2,1,0,8,10,9,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step396054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396056⟩, step396057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238108 : Forces 13 101 12 [2,1,0,8,10,9,6,0,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333395
  decide +kernel

theorem step156385 : Forces 13 101 11 [2,1,0,8,10,9,6,0,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238108
  decide +kernel

theorem step156386 : Forces 13 101 11 [2,1,0,8,0,9,6,10,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step156387 : Forces 13 101 11 [2,1,0,8,0,9,6,0,10,5,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step93428 : Forces 13 101 10 [2,1,0,8,0,9,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step156383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156384⟩, True.intro⟩, step156385⟩, True.intro⟩, True.intro⟩, step156386⟩, step156387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156388 : Forces 13 101 11 [2,1,0,8,0,0,6,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step156389 : Forces 13 101 11 [2,1,10,8,0,0,6,9,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396058 : Forces 13 101 14 [2,1,0,8,10,0,6,9,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396059 : Forces 13 101 14 [2,1,13,8,10,0,6,9,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429107 : Forces 13 101 15 [2,1,0,8,10,13,6,9,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429108 : Forces 13 101 15 [2,1,14,8,10,13,6,9,0,5,7,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step429109 : Forces 13 101 15 [2,1,0,8,10,13,6,9,14,5,7,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step396060 : Forces 13 101 14 [2,1,0,8,10,13,6,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step429107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396061 : Forces 13 101 14 [2,1,0,8,10,0,6,9,13,5,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step333396 : Forces 13 101 13 [2,1,0,8,10,0,6,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step396058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396059⟩, True.intro⟩, True.intro⟩, step396060⟩, True.intro⟩, True.intro⟩, step396061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238109 : Forces 13 101 12 [2,1,0,8,10,0,6,9,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333396
  decide +kernel

theorem step156390 : Forces 13 101 11 [2,1,0,8,10,0,6,9,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238109
  decide +kernel

theorem step156391 : Forces 13 101 11 [2,1,0,8,0,10,6,9,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step156392 : Forces 13 101 11 [2,1,0,8,0,0,6,9,10,5,7,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step93429 : Forces 13 101 10 [2,1,0,8,0,0,6,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step156388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156389⟩, True.intro⟩, step156390⟩, step156391⟩, True.intro⟩, True.intro⟩, step156392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93430 : Forces 13 101 10 [2,1,0,8,0,0,6,0,9,5,7,4] [] Required := by
  refine priced 9999 [(345,p 0x5ca41c99e39482c518828c2),(345,p 0x5ca41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step45293 : Forces 13 101 9 [2,1,0,8,0,0,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step93425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93426⟩, True.intro⟩, step93427⟩, step93428⟩, True.intro⟩, step93429⟩, step93430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93431 : Forces 13 101 10 [2,1,0,0,8,0,6,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step93432 : Forces 13 101 10 [2,1,9,0,8,0,6,0,0,5,7,4] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step156393 : Forces 13 101 11 [2,1,0,9,8,0,6,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step156394 : Forces 13 101 11 [2,1,10,9,8,0,6,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156395 : Forces 13 101 11 [2,1,0,9,8,10,6,0,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step156396 : Forces 13 101 11 [2,1,0,9,8,0,6,10,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step156397 : Forces 13 101 11 [2,1,0,9,8,0,6,0,10,5,7,4] [] Required := by
  refine priced 10000 [(278,p 0x325a0e4c831439882c518828c2),(833,p 0x2e520e44731439882c518828c2),(1667,p 0x318c)] ?_
  decide +kernel

theorem step93433 : Forces 13 101 10 [2,1,0,9,8,0,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step156393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156394⟩, True.intro⟩, True.intro⟩, step156395⟩, True.intro⟩, step156396⟩, step156397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93434 : Forces 13 101 10 [2,1,0,0,8,9,6,0,0,5,7,4] [] Required := by
  refine priced 10001 [(667,p 0x5d3210710830d1c318818c2),(2666,p 0x2a890838b1c318818c2),(667,p 0x1544841c2908),(667,p 0x4c84202908)] ?_
  decide +kernel

theorem step156398 : Forces 13 101 11 [2,1,0,0,8,0,6,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step156399 : Forces 13 101 11 [2,1,10,0,8,0,6,9,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396062 : Forces 13 101 14 [2,1,0,10,8,0,6,9,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396063 : Forces 13 101 14 [2,1,13,10,8,0,6,9,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429110 : Forces 13 101 15 [2,1,0,10,8,13,6,9,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429111 : Forces 13 101 15 [2,1,14,10,8,13,6,9,0,5,7,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step429112 : Forces 13 101 15 [2,1,0,10,8,13,6,9,14,5,7,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step396064 : Forces 13 101 14 [2,1,0,10,8,13,6,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step429110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396065 : Forces 13 101 14 [2,1,0,10,8,0,6,9,13,5,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step333397 : Forces 13 101 13 [2,1,0,10,8,0,6,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step396062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396063⟩, True.intro⟩, True.intro⟩, step396064⟩, True.intro⟩, True.intro⟩, step396065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238110 : Forces 13 101 12 [2,1,0,10,8,0,6,9,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333397
  decide +kernel

theorem step156400 : Forces 13 101 11 [2,1,0,10,8,0,6,9,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238110
  decide +kernel

theorem step156401 : Forces 13 101 11 [2,1,0,0,8,10,6,9,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step156402 : Forces 13 101 11 [2,1,0,0,8,0,6,9,10,5,7,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step93435 : Forces 13 101 10 [2,1,0,0,8,0,6,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step156398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156399⟩, step156400⟩, True.intro⟩, step156401⟩, True.intro⟩, True.intro⟩, step156402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93436 : Forces 13 101 10 [2,1,0,0,8,0,6,0,9,5,7,4] [] Required := by
  refine priced 10003 [(556,p 0x5ca41c990628f2c518828c2),(555,p 0x54941c78e628d24418820c2),(556,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step45294 : Forces 13 101 9 [2,1,0,0,8,0,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step93431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93432⟩, step93433⟩, True.intro⟩, step93434⟩, True.intro⟩, step93435⟩, step93436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93437 : Forces 13 101 10 [2,1,0,0,0,8,6,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step93438 : Forces 13 101 10 [2,1,9,0,0,8,6,0,0,5,7,4] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step156403 : Forces 13 101 11 [2,1,0,9,0,8,6,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step156404 : Forces 13 101 11 [2,1,10,9,0,8,6,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396066 : Forces 13 101 14 [2,1,0,9,10,8,6,0,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step396067 : Forces 13 101 14 [2,1,13,9,10,8,6,0,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396068 : Forces 13 101 14 [2,1,0,9,10,8,6,13,0,5,7,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step396069 : Forces 13 101 14 [2,1,0,9,10,8,6,0,13,5,7,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step333398 : Forces 13 101 13 [2,1,0,9,10,8,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step396066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396068⟩, step396069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238111 : Forces 13 101 12 [2,1,0,9,10,8,6,0,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333398
  decide +kernel

theorem step156405 : Forces 13 101 11 [2,1,0,9,10,8,6,0,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238111
  decide +kernel

theorem step156406 : Forces 13 101 11 [2,1,0,9,0,8,6,10,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step156407 : Forces 13 101 11 [2,1,0,9,0,8,6,0,10,5,7,4] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step93439 : Forces 13 101 10 [2,1,0,9,0,8,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step156403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156404⟩, True.intro⟩, step156405⟩, True.intro⟩, True.intro⟩, step156406⟩, step156407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93440 : Forces 13 101 10 [2,1,0,0,9,8,6,0,0,5,7,4] [] Required := by
  refine priced 10001 [(667,p 0x5d3210710830d1c318818c2),(2666,p 0x2a890838b1c318818c2),(667,p 0x1544841c2908),(667,p 0x4c84202908)] ?_
  decide +kernel

theorem step156408 : Forces 13 101 11 [2,1,0,0,0,8,6,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step156409 : Forces 13 101 11 [2,1,10,0,0,8,6,9,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396070 : Forces 13 101 14 [2,1,0,10,0,8,6,9,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396071 : Forces 13 101 14 [2,1,13,10,0,8,6,9,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396072 : Forces 13 101 14 [2,1,0,10,13,8,6,9,0,5,7,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step396073 : Forces 13 101 14 [2,1,0,10,0,8,6,9,13,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step333399 : Forces 13 101 13 [2,1,0,10,0,8,6,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step396070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396071⟩, True.intro⟩, step396072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238112 : Forces 13 101 12 [2,1,0,10,0,8,6,9,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333399
  decide +kernel

theorem step156410 : Forces 13 101 11 [2,1,0,10,0,8,6,9,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238112
  decide +kernel

theorem step156411 : Forces 13 101 11 [2,1,0,0,10,8,6,9,0,5,7,4] [] Required := by
  refine priced 9 [(1,p 0xb92940d1c318818c2),(1,p 0x14948d1c318818c2),(1,p 0x14948b1c318818c2),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step156412 : Forces 13 101 11 [2,1,0,0,0,8,6,9,10,5,7,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step93441 : Forces 13 101 10 [2,1,0,0,0,8,6,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step156408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156409⟩, step156410⟩, step156411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93442 : Forces 13 101 10 [2,1,0,0,0,8,6,0,9,5,7,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step45295 : Forces 13 101 9 [2,1,0,0,0,8,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step93437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93438⟩, step93439⟩, step93440⟩, True.intro⟩, True.intro⟩, step93441⟩, step93442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93443 : Forces 13 101 10 [2,1,0,0,0,0,6,8,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step93444 : Forces 13 101 10 [2,1,9,0,0,0,6,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step156413 : Forces 13 101 11 [2,1,0,9,0,0,6,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step156414 : Forces 13 101 11 [2,1,10,9,0,0,6,8,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396074 : Forces 13 101 14 [2,1,0,9,10,0,6,8,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396075 : Forces 13 101 14 [2,1,13,9,10,0,6,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396076 : Forces 13 101 14 [2,1,0,9,10,13,6,8,0,5,7,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step396077 : Forces 13 101 14 [2,1,0,9,10,0,6,8,13,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step333400 : Forces 13 101 13 [2,1,0,9,10,0,6,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step396074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396075⟩, True.intro⟩, True.intro⟩, step396076⟩, True.intro⟩, True.intro⟩, step396077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238113 : Forces 13 101 12 [2,1,0,9,10,0,6,8,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333400
  decide +kernel

theorem step156415 : Forces 13 101 11 [2,1,0,9,10,0,6,8,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238113
  decide +kernel

theorem step156416 : Forces 13 101 11 [2,1,0,9,0,10,6,8,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step156417 : Forces 13 101 11 [2,1,0,9,0,0,6,8,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step93445 : Forces 13 101 10 [2,1,0,9,0,0,6,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step156413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156414⟩, True.intro⟩, step156415⟩, step156416⟩, True.intro⟩, True.intro⟩, step156417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156418 : Forces 13 101 11 [2,1,0,0,9,0,6,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step156419 : Forces 13 101 11 [2,1,10,0,9,0,6,8,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396078 : Forces 13 101 14 [2,1,0,10,9,0,6,8,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396079 : Forces 13 101 14 [2,1,13,10,9,0,6,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396080 : Forces 13 101 14 [2,1,0,10,9,13,6,8,0,5,7,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step396081 : Forces 13 101 14 [2,1,0,10,9,0,6,8,13,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step333401 : Forces 13 101 13 [2,1,0,10,9,0,6,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step396078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396079⟩, True.intro⟩, True.intro⟩, step396080⟩, True.intro⟩, True.intro⟩, step396081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238114 : Forces 13 101 12 [2,1,0,10,9,0,6,8,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333401
  decide +kernel

theorem step156420 : Forces 13 101 11 [2,1,0,10,9,0,6,8,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238114
  decide +kernel

theorem step156421 : Forces 13 101 11 [2,1,0,0,9,10,6,8,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step156422 : Forces 13 101 11 [2,1,0,0,9,0,6,8,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step93446 : Forces 13 101 10 [2,1,0,0,9,0,6,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step156418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156419⟩, step156420⟩, True.intro⟩, step156421⟩, True.intro⟩, True.intro⟩, step156422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156423 : Forces 13 101 11 [2,1,0,0,0,9,6,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step156424 : Forces 13 101 11 [2,1,10,0,0,9,6,8,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396082 : Forces 13 101 14 [2,1,0,10,0,9,6,8,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396083 : Forces 13 101 14 [2,1,13,10,0,9,6,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396084 : Forces 13 101 14 [2,1,0,10,13,9,6,8,0,5,7,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step396085 : Forces 13 101 14 [2,1,0,10,0,9,6,8,13,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step333402 : Forces 13 101 13 [2,1,0,10,0,9,6,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step396082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396083⟩, True.intro⟩, step396084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238115 : Forces 13 101 12 [2,1,0,10,0,9,6,8,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333402
  decide +kernel

theorem step156425 : Forces 13 101 11 [2,1,0,10,0,9,6,8,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238115
  decide +kernel

theorem step156426 : Forces 13 101 11 [2,1,0,0,10,9,6,8,0,5,7,4] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step156427 : Forces 13 101 11 [2,1,0,0,0,9,6,8,10,5,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step93447 : Forces 13 101 10 [2,1,0,0,0,9,6,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step156423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156424⟩, step156425⟩, step156426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93448 : Forces 13 101 10 [2,1,0,0,0,0,6,8,9,5,7,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step45296 : Forces 13 101 9 [2,1,0,0,0,0,6,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step93443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93444⟩, step93445⟩, step93446⟩, step93447⟩, True.intro⟩, True.intro⟩, step93448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45297 : Forces 13 101 9 [2,1,0,0,0,0,6,0,8,5,7,4] [] Required := by
  refine priced 9 [(1,p 0xa9283913cd24418820c2),(1,p 0x990838f34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step20015 : Forces 13 101 8 [2,1,0,0,0,0,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step45291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45292⟩, step45293⟩, step45294⟩, step45295⟩, True.intro⟩, step45296⟩, step45297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20016 : Forces 13 101 8 [2,1,0,0,0,0,0,6,0,5,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step20017 : Forces 13 101 8 [2,1,7,0,0,0,0,6,0,5,0,4] [] Required := by
  refine priced 10002 [(667,p 0xc98b51931282a9a268c41862082902),(444,p 0xc98b51729282289a58841842082102),(445,p 0x325ad42529226962108),(444,p 0xb5ac89a294a),(444,p 0xb5ac79a294a),(223,p 0xb5ac318c)] ?_
  decide +kernel

theorem step45298 : Forces 13 101 9 [2,1,0,7,0,0,0,6,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step45299 : Forces 13 101 9 [2,1,8,7,0,0,0,6,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134d11ca40a51852882942),(1,p 0xc98b51925282689e3148),(1,p 0xc98b51325282279a2948)] ?_
  decide +kernel

theorem step45300 : Forces 13 101 9 [2,1,0,7,8,0,0,6,0,5,0,4] [] Required := by
  refine priced 9997 [(476,p 0x64c5a8c9894154c8314418834618830c2),(476,p 0x64c5a8c98941544831439882c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step93449 : Forces 13 101 10 [2,1,0,7,0,8,0,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93450 : Forces 13 101 10 [2,1,9,7,0,8,0,6,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0b94731320a41051862883142),(104,p 0x3262d464c4a0b9473131ca40e51862883142),(48,p 0x3262d464c4a0b9473111ca40e51862883142),(19,p 0x3262d464c4a0b9073111ca40e51852882942),(200,p 0x3262d464c4a0b90731118a40c51852882942),(200,p 0x3262d464c4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0890730f18a40a51852882942),(57,p 0xc98b5192d282241cc3c52902946),(38,p 0xc98b51929282241cc3c52902946),(19,p 0xc98b51529282241cc3452902946),(915,p 0x64c5a85252447398314a)] ?_
  decide +kernel

theorem step93451 : Forces 13 101 10 [2,1,0,7,9,8,0,6,0,5,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step93452 : Forces 13 101 10 [2,1,0,7,0,8,9,6,0,5,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(625,p 0x19316a2e525025271e314824418820c2),(208,p 0xc98b51529281e314824418820c2)] ?_
  decide +kernel

theorem step93453 : Forces 13 101 10 [2,1,0,7,0,8,0,6,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156428 : Forces 13 101 11 [2,1,0,7,0,8,0,6,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156429 : Forces 13 101 11 [2,1,10,7,0,8,0,6,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step156430 : Forces 13 101 11 [2,1,0,7,10,8,0,6,0,5,9,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step156431 : Forces 13 101 11 [2,1,0,7,0,8,10,6,0,5,9,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step156432 : Forces 13 101 11 [2,1,0,7,0,8,0,6,10,5,9,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93454 : Forces 13 101 10 [2,1,0,7,0,8,0,6,0,5,9,4] [] Required := by
  refine splitGap ?_ step156428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156429⟩, True.intro⟩, step156430⟩, True.intro⟩, step156431⟩, True.intro⟩, step156432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45301 : Forces 13 101 9 [2,1,0,7,0,8,0,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step93449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93450⟩, True.intro⟩, step93451⟩, True.intro⟩, step93452⟩, True.intro⟩, step93453⟩, True.intro⟩, step93454⟩, True.intro⟩
  decide +kernel

theorem step93455 : Forces 13 101 10 [2,1,0,7,0,0,8,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step93456 : Forces 13 101 10 [2,1,9,7,0,0,8,6,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e55320a41051862883142),(104,p 0x3262d464c4a05a4e5531ca40e51862883142),(48,p 0x3262d464c4a05a4e5511ca40e51862883142),(19,p 0x3262d464c4a05a4e4511ca40e51852882942),(200,p 0x3262d464c4a05a4e45118a40c51852882942),(200,p 0x3262d464c4a0524e45118a40c51852882942),(19,p 0x3262d464b4a0524e45118a40c51852882942),(19,p 0x19316a325a5044f18a40a51852882942),(57,p 0x64c5a8c9694113c52902946),(38,p 0x64c5a8c9494113c52902946),(19,p 0x64c5a8a9494113452902946),(915,p 0x3262d429291e314a)] ?_
  decide +kernel

theorem step93457 : Forces 13 101 10 [2,1,0,7,9,0,8,6,0,5,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step93458 : Forces 13 101 10 [2,1,0,7,0,9,8,6,0,5,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(625,p 0x19316a2e525025271e314824418820c2),(208,p 0xc98b51529281e314824418820c2)] ?_
  decide +kernel

theorem step93459 : Forces 13 101 10 [2,1,0,7,0,0,8,6,9,5,0,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step93460 : Forces 13 101 10 [2,1,0,7,0,0,8,6,0,5,9,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step45302 : Forces 13 101 9 [2,1,0,7,0,0,8,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step93455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93456⟩, True.intro⟩, step93457⟩, step93458⟩, True.intro⟩, True.intro⟩, step93459⟩, True.intro⟩, step93460⟩, True.intro⟩
  decide +kernel

theorem step45303 : Forces 13 101 9 [2,1,0,7,0,0,0,6,8,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step93461 : Forces 13 101 10 [2,1,0,7,0,0,0,6,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step93462 : Forces 13 101 10 [2,1,9,7,0,0,0,6,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step156433 : Forces 13 101 11 [2,1,0,7,9,0,0,6,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step156434 : Forces 13 101 11 [2,1,10,7,9,0,0,6,0,5,8,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step238116 : Forces 13 101 12 [2,1,0,7,9,10,0,6,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step238117 : Forces 13 101 12 [2,1,11,7,9,10,0,6,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step238118 : Forces 13 101 12 [2,1,0,7,9,10,11,6,0,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step238119 : Forces 13 101 12 [2,1,0,7,9,10,0,6,11,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step156435 : Forces 13 101 11 [2,1,0,7,9,10,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step238116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238118⟩, True.intro⟩, step238119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156436 : Forces 13 101 11 [2,1,0,7,9,0,10,6,0,5,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step156437 : Forces 13 101 11 [2,1,0,7,9,0,0,6,10,5,8,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step93463 : Forces 13 101 10 [2,1,0,7,9,0,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step156433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156434⟩, True.intro⟩, True.intro⟩, step156435⟩, step156436⟩, True.intro⟩, step156437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156438 : Forces 13 101 11 [2,1,0,7,0,9,0,6,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156439 : Forces 13 101 11 [2,1,10,7,0,9,0,6,0,5,8,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step156440 : Forces 13 101 11 [2,1,0,7,10,9,0,6,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step238120 : Forces 13 101 12 [2,1,0,7,0,9,10,6,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step238121 : Forces 13 101 12 [2,1,11,7,0,9,10,6,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step429113 : Forces 13 101 15 [2,1,0,7,11,9,10,6,0,5,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429114 : Forces 13 101 15 [2,1,14,7,11,9,10,6,0,5,8,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429115 : Forces 13 101 15 [2,1,0,7,11,9,10,6,14,5,8,4] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step396086 : Forces 13 101 14 [2,1,0,7,11,9,10,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step429113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333403 : Forces 13 101 13 [2,1,0,7,11,9,10,6,0,5,8,4] [] Required := by
  refine advance 9 11 ?_ step396086
  decide +kernel

theorem step238122 : Forces 13 101 12 [2,1,0,7,11,9,10,6,0,5,8,4] [] Required := by
  refine advance 10 12 ?_ step333403
  decide +kernel

theorem step238123 : Forces 13 101 12 [2,1,0,7,0,9,10,6,11,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step156441 : Forces 13 101 11 [2,1,0,7,0,9,10,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step238120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238121⟩, True.intro⟩, step238122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156442 : Forces 13 101 11 [2,1,0,7,0,9,0,6,10,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93464 : Forces 13 101 10 [2,1,0,7,0,9,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step156438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156439⟩, True.intro⟩, step156440⟩, True.intro⟩, step156441⟩, True.intro⟩, step156442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156443 : Forces 13 101 11 [2,1,0,7,0,0,9,6,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step156444 : Forces 13 101 11 [2,1,10,7,0,0,9,6,0,5,8,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step156445 : Forces 13 101 11 [2,1,0,7,10,0,9,6,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step238124 : Forces 13 101 12 [2,1,0,7,0,10,9,6,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step238125 : Forces 13 101 12 [2,1,11,7,0,10,9,6,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step429116 : Forces 13 101 15 [2,1,0,7,11,10,9,6,0,5,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429117 : Forces 13 101 15 [2,1,14,7,11,10,9,6,0,5,8,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429118 : Forces 13 101 15 [2,1,0,7,11,10,9,6,14,5,8,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step396087 : Forces 13 101 14 [2,1,0,7,11,10,9,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step429116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333404 : Forces 13 101 13 [2,1,0,7,11,10,9,6,0,5,8,4] [] Required := by
  refine advance 9 11 ?_ step396087
  decide +kernel

theorem step238126 : Forces 13 101 12 [2,1,0,7,11,10,9,6,0,5,8,4] [] Required := by
  refine advance 10 12 ?_ step333404
  decide +kernel

theorem step238127 : Forces 13 101 12 [2,1,0,7,0,10,9,6,11,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step156446 : Forces 13 101 11 [2,1,0,7,0,10,9,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step238124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238125⟩, True.intro⟩, step238126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156447 : Forces 13 101 11 [2,1,0,7,0,0,9,6,10,5,8,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step93465 : Forces 13 101 10 [2,1,0,7,0,0,9,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step156443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156444⟩, True.intro⟩, step156445⟩, step156446⟩, True.intro⟩, True.intro⟩, step156447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93466 : Forces 13 101 10 [2,1,0,7,0,0,0,6,9,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step45304 : Forces 13 101 9 [2,1,0,7,0,0,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step93461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93462⟩, True.intro⟩, step93463⟩, step93464⟩, step93465⟩, True.intro⟩, step93466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20018 : Forces 13 101 8 [2,1,0,7,0,0,0,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step45298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45299⟩, True.intro⟩, step45300⟩, step45301⟩, step45302⟩, True.intro⟩, step45303⟩, True.intro⟩, step45304⟩, True.intro⟩
  decide +kernel

end Pure13L101
