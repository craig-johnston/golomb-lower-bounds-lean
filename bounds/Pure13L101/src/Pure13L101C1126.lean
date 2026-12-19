import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35517 : Forces 13 101 9 [1,4,0,0,3,0,6,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step75495 : Forces 13 101 10 [1,4,8,0,3,0,6,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step75496 : Forces 13 101 10 [1,4,8,9,3,0,6,0,0,7,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step75497 : Forces 13 101 10 [1,4,8,0,3,9,6,0,0,7,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step135413 : Forces 13 101 11 [1,4,8,0,3,0,6,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step135414 : Forces 13 101 11 [1,4,8,10,3,0,6,9,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step135415 : Forces 13 101 11 [1,4,8,0,3,10,6,9,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step135416 : Forces 13 101 11 [1,4,8,0,3,0,6,9,10,7,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step135417 : Forces 13 101 11 [1,4,8,0,3,0,6,9,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step75498 : Forces 13 101 10 [1,4,8,0,3,0,6,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step135413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135414⟩, True.intro⟩, step135415⟩, True.intro⟩, True.intro⟩, step135416⟩, True.intro⟩, step135417⟩, True.intro⟩
  decide +kernel

theorem step135418 : Forces 13 101 11 [1,4,8,0,3,0,6,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step135419 : Forces 13 101 11 [1,4,8,10,3,0,6,0,9,7,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step135420 : Forces 13 101 11 [1,4,8,0,3,10,6,0,9,7,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step135421 : Forces 13 101 11 [1,4,8,0,3,0,6,10,9,7,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step135422 : Forces 13 101 11 [1,4,8,0,3,0,6,0,9,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step75499 : Forces 13 101 10 [1,4,8,0,3,0,6,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step135418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135419⟩, True.intro⟩, step135420⟩, True.intro⟩, step135421⟩, True.intro⟩, True.intro⟩, step135422⟩, True.intro⟩
  decide +kernel

theorem step135423 : Forces 13 101 11 [1,4,8,0,3,0,6,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step135424 : Forces 13 101 11 [1,4,8,10,3,0,6,0,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step135425 : Forces 13 101 11 [1,4,8,0,3,10,6,0,0,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step135426 : Forces 13 101 11 [1,4,8,0,3,0,6,10,0,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step418621 : Forces 13 101 15 [1,4,8,0,3,0,6,0,10,7,9,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step418622 : Forces 13 101 15 [1,4,8,14,3,0,6,0,10,7,9,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step418623 : Forces 13 101 15 [1,4,8,0,3,14,6,0,10,7,9,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step438636 : Forces 13 101 16 [1,4,8,0,3,0,6,14,10,7,9,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438637 : Forces 13 101 16 [1,4,8,15,3,0,6,14,10,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step438638 : Forces 13 101 16 [1,4,8,0,3,15,6,14,10,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step418624 : Forces 13 101 15 [1,4,8,0,3,0,6,14,10,7,9,2] [] Required := by
  refine splitGap ?_ step438636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438637⟩, True.intro⟩, step438638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377758 : Forces 13 101 14 [1,4,8,0,3,0,6,0,10,7,9,2] [] Required := by
  refine splitGap ?_ step418621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418622⟩, True.intro⟩, step418623⟩, True.intro⟩, step418624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304648 : Forces 13 101 13 [1,4,8,0,3,0,6,0,10,7,9,2] [] Required := by
  refine advance 0 3 ?_ step377758
  decide +kernel

theorem step212038 : Forces 13 101 12 [1,4,8,0,3,0,6,0,10,7,9,2] [] Required := by
  refine advance 1 3 ?_ step304648
  decide +kernel

theorem step135427 : Forces 13 101 11 [1,4,8,0,3,0,6,0,10,7,9,2] [] Required := by
  refine advance 10 12 ?_ step212038
  decide +kernel

theorem step75500 : Forces 13 101 10 [1,4,8,0,3,0,6,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step135423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135424⟩, True.intro⟩, step135425⟩, True.intro⟩, step135426⟩, step135427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35518 : Forces 13 101 9 [1,4,8,0,3,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step75495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75496⟩, True.intro⟩, step75497⟩, True.intro⟩, step75498⟩, step75499⟩, True.intro⟩, step75500⟩, True.intro⟩
  decide +kernel

theorem step75501 : Forces 13 101 10 [1,4,0,8,3,0,6,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step75502 : Forces 13 101 10 [1,4,9,8,3,0,6,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step75503 : Forces 13 101 10 [1,4,0,8,3,9,6,0,0,7,0,2] [] Required := by
  refine priced 10000 [(77,p 0x3262d46592907128308414420834518828c2),(461,p 0x3262d46552907108308414420834518828c2),(539,p 0xc98b51954941c420c2c418820c2),(846,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step75504 : Forces 13 101 10 [1,4,0,8,3,0,6,9,0,7,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step75505 : Forces 13 101 10 [1,4,0,8,3,0,6,0,9,7,0,2] [] Required := by
  refine priced 9999 [(270,p 0x3262d4316932520e4c9314418834518828c2),(811,p 0x3262d431692a520e44831439882c518828c2),(270,p 0xc5ac318c)] ?_
  decide +kernel

theorem step75506 : Forces 13 101 10 [1,4,0,8,3,0,6,0,0,7,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step35519 : Forces 13 101 9 [1,4,0,8,3,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step75501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75502⟩, True.intro⟩, True.intro⟩, step75503⟩, True.intro⟩, step75504⟩, step75505⟩, True.intro⟩, step75506⟩, True.intro⟩
  decide +kernel

theorem step35520 : Forces 13 101 9 [1,4,0,0,3,8,6,0,0,7,0,2] [] Required := by
  refine priced 9998 [(304,p 0x64c5a8cb2620e29061482933c718838c2),(87,p 0x64c5a8cb2620e29061482913c618830c2),(174,p 0x19316a32990838f1c318818c2),(1261,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step75507 : Forces 13 101 10 [1,4,0,0,3,0,6,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step75508 : Forces 13 101 10 [1,4,9,0,3,0,6,8,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step75509 : Forces 13 101 10 [1,4,0,9,3,0,6,8,0,7,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step75510 : Forces 13 101 10 [1,4,0,0,3,9,6,8,0,7,0,2] [] Required := by
  refine priced 10000 [(296,p 0x3262d464c4a0624e292614929344718838c2),(142,p 0x3262d464c4a0624e29261492912c518828c2),(1289,p 0x64c5a8992940b1c318818c2),(116,p 0x3262d425291618c6)] ?_
  decide +kernel

theorem step75511 : Forces 13 101 10 [1,4,0,0,3,0,6,8,9,7,0,2] [] Required := by
  refine priced 10002 [(75,p 0x19316a18b48c5a0990628f34518828c2),(373,p 0x19316a18b48c5a0990628f2c518828c2),(74,p 0x19316a18b48c5a0890628f2c518828c2),(299,p 0x19316a18b48c5a0890628d2c518828c2),(75,p 0xc98b50c5a4890628d2c518818c2),(149,p 0x64c5a878e628d1c318818c2),(373,p 0x64c5a878e628b1c318818c2),(149,p 0x64c5a878c628b1c318818c2),(75,p 0x3262d4)] ?_
  decide +kernel

theorem step135428 : Forces 13 101 11 [1,4,0,0,3,0,6,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step135429 : Forces 13 101 11 [1,4,10,0,3,0,6,8,0,7,9,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step304649 : Forces 13 101 13 [1,4,0,10,3,0,6,8,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step304650 : Forces 13 101 13 [1,4,12,10,3,0,6,8,0,7,9,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step304651 : Forces 13 101 13 [1,4,0,10,3,12,6,8,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step304652 : Forces 13 101 13 [1,4,0,10,3,0,6,8,12,7,9,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step212039 : Forces 13 101 12 [1,4,0,10,3,0,6,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step304649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304650⟩, True.intro⟩, True.intro⟩, step304651⟩, True.intro⟩, True.intro⟩, step304652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135430 : Forces 13 101 11 [1,4,0,10,3,0,6,8,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step212039
  decide +kernel

theorem step135431 : Forces 13 101 11 [1,4,0,0,3,10,6,8,0,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step135432 : Forces 13 101 11 [1,4,0,0,3,0,6,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step75512 : Forces 13 101 10 [1,4,0,0,3,0,6,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step135428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135429⟩, step135430⟩, True.intro⟩, step135431⟩, True.intro⟩, True.intro⟩, step135432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35521 : Forces 13 101 9 [1,4,0,0,3,0,6,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step75507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75508⟩, step75509⟩, True.intro⟩, step75510⟩, True.intro⟩, True.intro⟩, step75511⟩, True.intro⟩, step75512⟩, True.intro⟩
  decide +kernel

theorem step75513 : Forces 13 101 10 [1,4,0,0,3,0,6,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step135433 : Forces 13 101 11 [1,4,9,0,3,0,6,0,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step135434 : Forces 13 101 11 [1,4,9,10,3,0,6,0,8,7,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step135435 : Forces 13 101 11 [1,4,9,0,3,10,6,0,8,7,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step135436 : Forces 13 101 11 [1,4,9,0,3,0,6,10,8,7,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step212040 : Forces 13 101 12 [1,4,9,0,3,0,6,0,8,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step212041 : Forces 13 101 12 [1,4,9,11,3,0,6,0,8,7,10,2] [] Required := by
  refine collision 1 5 8 12 27 ?_
  decide +kernel

theorem step212042 : Forces 13 101 12 [1,4,9,0,3,11,6,0,8,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step212043 : Forces 13 101 12 [1,4,9,0,3,0,6,11,8,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step135437 : Forces 13 101 11 [1,4,9,0,3,0,6,0,8,7,10,2] [] Required := by
  refine splitGap ?_ step212040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212041⟩, True.intro⟩, step212042⟩, True.intro⟩, step212043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75514 : Forces 13 101 10 [1,4,9,0,3,0,6,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step135433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135434⟩, True.intro⟩, step135435⟩, True.intro⟩, step135436⟩, True.intro⟩, True.intro⟩, step135437⟩, True.intro⟩
  decide +kernel

theorem step135438 : Forces 13 101 11 [1,4,0,9,3,0,6,0,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step135439 : Forces 13 101 11 [1,4,10,9,3,0,6,0,8,7,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step135440 : Forces 13 101 11 [1,4,0,9,3,10,6,0,8,7,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b499310714830a4144a083c718838c2),(714,p 0xc98b50c5a4a948388418420a2c518828c2),(1667,p 0x62d6)] ?_
  decide +kernel

theorem step135441 : Forces 13 101 11 [1,4,0,9,3,0,6,10,8,7,0,2] [] Required := by
  refine priced 10000 [(833,p 0xc98b50c5a462d04c831439882c518828c2),(834,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step135442 : Forces 13 101 11 [1,4,0,9,3,0,6,0,8,7,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step75515 : Forces 13 101 10 [1,4,0,9,3,0,6,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step135438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135439⟩, True.intro⟩, True.intro⟩, step135440⟩, True.intro⟩, step135441⟩, True.intro⟩, True.intro⟩, step135442⟩, True.intro⟩
  decide +kernel

theorem step75516 : Forces 13 101 10 [1,4,0,0,3,9,6,0,8,7,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step75517 : Forces 13 101 10 [1,4,0,0,3,0,6,9,8,7,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step135443 : Forces 13 101 11 [1,4,0,0,3,0,6,0,8,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step135444 : Forces 13 101 11 [1,4,10,0,3,0,6,0,8,7,9,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step304653 : Forces 13 101 13 [1,4,0,10,3,0,6,0,8,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304654 : Forces 13 101 13 [1,4,12,10,3,0,6,0,8,7,9,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step304655 : Forces 13 101 13 [1,4,0,10,3,12,6,0,8,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step304656 : Forces 13 101 13 [1,4,0,10,3,0,6,12,8,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step212044 : Forces 13 101 12 [1,4,0,10,3,0,6,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step304653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304654⟩, True.intro⟩, True.intro⟩, step304655⟩, True.intro⟩, step304656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135445 : Forces 13 101 11 [1,4,0,10,3,0,6,0,8,7,9,2] [] Required := by
  refine advance 10 12 ?_ step212044
  decide +kernel

theorem step135446 : Forces 13 101 11 [1,4,0,0,3,10,6,0,8,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step135447 : Forces 13 101 11 [1,4,0,0,3,0,6,10,8,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step75518 : Forces 13 101 10 [1,4,0,0,3,0,6,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step135443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135444⟩, step135445⟩, True.intro⟩, step135446⟩, True.intro⟩, step135447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35522 : Forces 13 101 9 [1,4,0,0,3,0,6,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step75513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75514⟩, step75515⟩, True.intro⟩, step75516⟩, True.intro⟩, step75517⟩, True.intro⟩, True.intro⟩, step75518⟩, True.intro⟩
  decide +kernel

theorem step75519 : Forces 13 101 10 [1,4,0,0,3,0,6,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212045 : Forces 13 101 12 [1,4,9,0,3,0,6,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step212046 : Forces 13 101 12 [1,4,9,11,3,0,6,0,0,7,8,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step212047 : Forces 13 101 12 [1,4,9,0,3,11,6,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step212048 : Forces 13 101 12 [1,4,9,0,3,0,6,11,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step304657 : Forces 13 101 13 [1,4,9,0,3,0,6,0,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step304658 : Forces 13 101 13 [1,4,9,12,3,0,6,0,11,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step304659 : Forces 13 101 13 [1,4,9,0,3,12,6,0,11,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step304660 : Forces 13 101 13 [1,4,9,0,3,0,6,12,11,7,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step212049 : Forces 13 101 12 [1,4,9,0,3,0,6,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step304657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304658⟩, True.intro⟩, step304659⟩, True.intro⟩, step304660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135448 : Forces 13 101 11 [1,4,9,0,3,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step212045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212046⟩, True.intro⟩, step212047⟩, True.intro⟩, step212048⟩, step212049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75520 : Forces 13 101 10 [1,4,9,0,3,0,6,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step135448
  decide +kernel

theorem step212050 : Forces 13 101 12 [1,4,0,9,3,0,6,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step212051 : Forces 13 101 12 [1,4,11,9,3,0,6,0,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step212052 : Forces 13 101 12 [1,4,0,9,3,11,6,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step212053 : Forces 13 101 12 [1,4,0,9,3,0,6,11,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step377759 : Forces 13 101 14 [1,4,0,9,3,0,6,0,11,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step377760 : Forces 13 101 14 [1,4,13,9,3,0,6,0,11,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step418625 : Forces 13 101 15 [1,4,0,9,3,13,6,0,11,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step418626 : Forces 13 101 15 [1,4,14,9,3,13,6,0,11,7,8,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step418627 : Forces 13 101 15 [1,4,0,9,3,13,6,14,11,7,8,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step377761 : Forces 13 101 14 [1,4,0,9,3,13,6,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step418625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418628 : Forces 13 101 15 [1,4,0,9,3,0,6,13,11,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418629 : Forces 13 101 15 [1,4,14,9,3,0,6,13,11,7,8,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step418630 : Forces 13 101 15 [1,4,0,9,3,14,6,13,11,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step377762 : Forces 13 101 14 [1,4,0,9,3,0,6,13,11,7,8,2] [] Required := by
  refine splitGap ?_ step418628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418629⟩, True.intro⟩, True.intro⟩, step418630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304661 : Forces 13 101 13 [1,4,0,9,3,0,6,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step377759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377760⟩, True.intro⟩, True.intro⟩, step377761⟩, True.intro⟩, step377762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212054 : Forces 13 101 12 [1,4,0,9,3,0,6,0,11,7,8,2] [] Required := by
  refine advance 3 5 ?_ step304661
  decide +kernel

theorem step135449 : Forces 13 101 11 [1,4,0,9,3,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step212050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212051⟩, True.intro⟩, True.intro⟩, step212052⟩, True.intro⟩, step212053⟩, step212054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75521 : Forces 13 101 10 [1,4,0,9,3,0,6,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step135449
  decide +kernel

theorem step75522 : Forces 13 101 10 [1,4,0,0,3,9,6,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step75523 : Forces 13 101 10 [1,4,0,0,3,0,6,9,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step212055 : Forces 13 101 12 [1,4,0,0,3,0,6,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212056 : Forces 13 101 12 [1,4,11,0,3,0,6,0,9,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step304662 : Forces 13 101 13 [1,4,0,11,3,0,6,0,9,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304663 : Forces 13 101 13 [1,4,12,11,3,0,6,0,9,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step304664 : Forces 13 101 13 [1,4,0,11,3,12,6,0,9,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step304665 : Forces 13 101 13 [1,4,0,11,3,0,6,12,9,7,8,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step212057 : Forces 13 101 12 [1,4,0,11,3,0,6,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step304662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304663⟩, True.intro⟩, True.intro⟩, step304664⟩, True.intro⟩, step304665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212058 : Forces 13 101 12 [1,4,0,0,3,11,6,0,9,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step212059 : Forces 13 101 12 [1,4,0,0,3,0,6,11,9,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step135450 : Forces 13 101 11 [1,4,0,0,3,0,6,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step212055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212056⟩, step212057⟩, True.intro⟩, step212058⟩, True.intro⟩, step212059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75524 : Forces 13 101 10 [1,4,0,0,3,0,6,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step135450
  decide +kernel

theorem step35523 : Forces 13 101 9 [1,4,0,0,3,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step75519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75520⟩, step75521⟩, True.intro⟩, step75522⟩, True.intro⟩, step75523⟩, step75524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15854 : Forces 13 101 8 [1,4,0,0,3,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step35517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35518⟩, step35519⟩, True.intro⟩, step35520⟩, True.intro⟩, step35521⟩, step35522⟩, True.intro⟩, step35523⟩, True.intro⟩
  decide +kernel

end Pure13L101
