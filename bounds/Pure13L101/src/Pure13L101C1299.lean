import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38086 : Forces 13 101 9 [1,5,0,4,0,0,3,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step38087 : Forces 13 101 9 [1,5,8,4,0,0,3,0,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step79935 : Forces 13 101 10 [1,5,0,4,8,0,3,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step79936 : Forces 13 101 10 [1,5,9,4,8,0,3,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step79937 : Forces 13 101 10 [1,5,0,4,8,9,3,0,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step79938 : Forces 13 101 10 [1,5,0,4,8,0,3,9,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step79939 : Forces 13 101 10 [1,5,0,4,8,0,3,0,9,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d431692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step140498 : Forces 13 101 11 [1,5,0,4,8,0,3,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step140499 : Forces 13 101 11 [1,5,10,4,8,0,3,0,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step140500 : Forces 13 101 11 [1,5,0,4,8,10,3,0,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step140501 : Forces 13 101 11 [1,5,0,4,8,0,3,10,0,7,9,2] [] Required := by
  refine priced 10000 [(139,p 0x64c4a0624e4c831441882c518828c2),(972,p 0x64a4a0524e44831439882c518828c2),(417,p 0x94a4398c)] ?_
  decide +kernel

theorem step140502 : Forces 13 101 11 [1,5,0,4,8,0,3,0,10,7,9,2] [] Required := by
  refine priced 9998 [(667,p 0x2a520e44831439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step79940 : Forces 13 101 10 [1,5,0,4,8,0,3,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step140498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140499⟩, True.intro⟩, True.intro⟩, step140500⟩, True.intro⟩, step140501⟩, step140502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38088 : Forces 13 101 9 [1,5,0,4,8,0,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step79935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79936⟩, True.intro⟩, True.intro⟩, step79937⟩, True.intro⟩, step79938⟩, step79939⟩, True.intro⟩, step79940⟩, True.intro⟩
  decide +kernel

theorem step79941 : Forces 13 101 10 [1,5,0,4,0,8,3,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step79942 : Forces 13 101 10 [1,5,9,4,0,8,3,0,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8ca64a0e21061e3148),(1,p 0x64c5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step79943 : Forces 13 101 10 [1,5,0,4,9,8,3,0,0,7,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d4659310714830941442083c718838c2),(3,p 0x64c5a8aa2420e1c318818c2),(1,p 0xc98b51544841c18c6),(2,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step140503 : Forces 13 101 11 [1,5,0,4,0,8,3,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step140504 : Forces 13 101 11 [1,5,10,4,0,8,3,9,0,7,0,2] [] Required := by
  refine collision 0 4 5 8 20 ?_
  decide +kernel

theorem step140505 : Forces 13 101 11 [1,5,0,4,10,8,3,9,0,7,0,2] [] Required := by
  refine priced 10005 [(667,p 0xc98b519312818938a4984a4a3c718838c2),(1666,p 0x62d6)] ?_
  decide +kernel

theorem step140506 : Forces 13 101 11 [1,5,0,4,0,8,3,9,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step140507 : Forces 13 101 11 [1,5,0,4,0,8,3,9,0,7,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step79944 : Forces 13 101 10 [1,5,0,4,0,8,3,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step140503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140504⟩, True.intro⟩, step140505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140506⟩, True.intro⟩, step140507⟩, True.intro⟩
  decide +kernel

theorem step79945 : Forces 13 101 10 [1,5,0,4,0,8,3,0,9,7,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d431692a520e25061e394824418820c2),(1111,p 0x3262d43169264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step79946 : Forces 13 101 10 [1,5,0,4,0,8,3,0,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step38089 : Forces 13 101 9 [1,5,0,4,0,8,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step79941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79942⟩, True.intro⟩, step79943⟩, True.intro⟩, True.intro⟩, step79944⟩, step79945⟩, True.intro⟩, step79946⟩, True.intro⟩
  decide +kernel

theorem step79947 : Forces 13 101 10 [1,5,0,4,0,0,3,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step79948 : Forces 13 101 10 [1,5,9,4,0,0,3,8,0,7,0,2] [] Required := by
  refine priced 10000 [(161,p 0x3262d464a4a0524e4d11ca40a51852882942),(323,p 0x3262d464a4a0524e44f14a40a51852882942),(806,p 0x64c5a8a94940949c89e2948),(968,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step79949 : Forces 13 101 10 [1,5,0,4,9,0,3,8,0,7,0,2] [] Required := by
  refine priced 10000 [(139,p 0x3262d464c4a0624e4c831441882c518828c2),(139,p 0x3262d464c4a05a4e44831441882c518828c2),(694,p 0x3262d464a4a0524e44831441882c518828c2),(139,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step140508 : Forces 13 101 11 [1,5,0,4,0,9,3,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step140509 : Forces 13 101 11 [1,5,10,4,0,9,3,8,0,7,0,2] [] Required := by
  refine collision 0 4 5 8 20 ?_
  decide +kernel

theorem step140510 : Forces 13 101 11 [1,5,0,4,10,9,3,8,0,7,0,2] [] Required := by
  refine priced 10005 [(667,p 0xc98b519312818938a4984a4a3c718838c2),(1666,p 0x62d6)] ?_
  decide +kernel

theorem step140511 : Forces 13 101 11 [1,5,0,4,0,9,3,8,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step140512 : Forces 13 101 11 [1,5,0,4,0,9,3,8,0,7,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step79950 : Forces 13 101 10 [1,5,0,4,0,9,3,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step140508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140509⟩, True.intro⟩, step140510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140511⟩, True.intro⟩, step140512⟩, True.intro⟩
  decide +kernel

theorem step79951 : Forces 13 101 10 [1,5,0,4,0,0,3,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step79952 : Forces 13 101 10 [1,5,0,4,0,0,3,8,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step38090 : Forces 13 101 9 [1,5,0,4,0,0,3,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step79947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79948⟩, True.intro⟩, step79949⟩, step79950⟩, True.intro⟩, True.intro⟩, step79951⟩, True.intro⟩, step79952⟩, True.intro⟩
  decide +kernel

theorem step38091 : Forces 13 101 9 [1,5,0,4,0,0,3,0,8,7,0,2] [] Required := by
  refine priced 10003 [(476,p 0x64c5a862d254a41c89e39482c518828c2),(953,p 0x64c5a862d254a41c89e394824418820c2)] ?_
  decide +kernel

theorem step79953 : Forces 13 101 10 [1,5,0,4,0,0,3,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step79954 : Forces 13 101 10 [1,5,9,4,0,0,3,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step218156 : Forces 13 101 12 [1,5,0,4,9,0,3,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218157 : Forces 13 101 12 [1,5,11,4,9,0,3,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step311296 : Forces 13 101 13 [1,5,0,4,9,11,3,0,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step311297 : Forces 13 101 13 [1,5,12,4,9,11,3,0,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step311298 : Forces 13 101 13 [1,5,0,4,9,11,3,12,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step311299 : Forces 13 101 13 [1,5,0,4,9,11,3,0,12,7,8,2] [] Required := by
  refine collision 3 7 8 11 27 ?_
  decide +kernel

theorem step218158 : Forces 13 101 12 [1,5,0,4,9,11,3,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step311296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311298⟩, step311299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311300 : Forces 13 101 13 [1,5,0,4,9,0,3,11,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step311301 : Forces 13 101 13 [1,5,12,4,9,0,3,11,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step311302 : Forces 13 101 13 [1,5,0,4,9,12,3,11,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step311303 : Forces 13 101 13 [1,5,0,4,9,0,3,11,12,7,8,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314398834518828c2),(527,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step218159 : Forces 13 101 12 [1,5,0,4,9,0,3,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step311300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311301⟩, True.intro⟩, True.intro⟩, step311302⟩, True.intro⟩, True.intro⟩, step311303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311304 : Forces 13 101 13 [1,5,0,4,9,0,3,0,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311305 : Forces 13 101 13 [1,5,12,4,9,0,3,0,11,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step311306 : Forces 13 101 13 [1,5,0,4,9,12,3,0,11,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step311307 : Forces 13 101 13 [1,5,0,4,9,0,3,12,11,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step218160 : Forces 13 101 12 [1,5,0,4,9,0,3,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step311304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311305⟩, True.intro⟩, True.intro⟩, step311306⟩, True.intro⟩, step311307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140513 : Forces 13 101 11 [1,5,0,4,9,0,3,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step218156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218157⟩, True.intro⟩, True.intro⟩, step218158⟩, True.intro⟩, step218159⟩, step218160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79955 : Forces 13 101 10 [1,5,0,4,9,0,3,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step140513
  decide +kernel

theorem step218161 : Forces 13 101 12 [1,5,0,4,0,9,3,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step218162 : Forces 13 101 12 [1,5,11,4,0,9,3,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step218163 : Forces 13 101 12 [1,5,0,4,11,9,3,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step382646 : Forces 13 101 14 [1,5,0,4,0,9,3,11,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step382647 : Forces 13 101 14 [1,5,13,4,0,9,3,11,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step382648 : Forces 13 101 14 [1,5,0,4,13,9,3,11,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step382649 : Forces 13 101 14 [1,5,0,4,0,9,3,11,13,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step311308 : Forces 13 101 13 [1,5,0,4,0,9,3,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step382646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382647⟩, True.intro⟩, step382648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218164 : Forces 13 101 12 [1,5,0,4,0,9,3,11,0,7,8,2] [] Required := by
  refine advance 5 7 ?_ step311308
  decide +kernel

theorem step218165 : Forces 13 101 12 [1,5,0,4,0,9,3,0,11,7,8,2] [] Required := by
  refine priced 10003 [(556,p 0x2a520e25061e394824418820c2),(1111,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step140514 : Forces 13 101 11 [1,5,0,4,0,9,3,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step218161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218162⟩, True.intro⟩, step218163⟩, True.intro⟩, True.intro⟩, step218164⟩, step218165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79956 : Forces 13 101 10 [1,5,0,4,0,9,3,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step140514
  decide +kernel

theorem step218166 : Forces 13 101 12 [1,5,0,4,0,0,3,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step218167 : Forces 13 101 12 [1,5,11,4,0,0,3,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step218168 : Forces 13 101 12 [1,5,0,4,11,0,3,9,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step382650 : Forces 13 101 14 [1,5,0,4,0,11,3,9,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step382651 : Forces 13 101 14 [1,5,13,4,0,11,3,9,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step382652 : Forces 13 101 14 [1,5,0,4,13,11,3,9,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step382653 : Forces 13 101 14 [1,5,0,4,0,11,3,9,13,7,8,2] [] Required := by
  refine priced 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step311309 : Forces 13 101 13 [1,5,0,4,0,11,3,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step382650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382651⟩, True.intro⟩, step382652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218169 : Forces 13 101 12 [1,5,0,4,0,11,3,9,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step311309
  decide +kernel

theorem step218170 : Forces 13 101 12 [1,5,0,4,0,0,3,9,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step140515 : Forces 13 101 11 [1,5,0,4,0,0,3,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step218166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218167⟩, True.intro⟩, step218168⟩, step218169⟩, True.intro⟩, True.intro⟩, step218170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79957 : Forces 13 101 10 [1,5,0,4,0,0,3,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step140515
  decide +kernel

theorem step79958 : Forces 13 101 10 [1,5,0,4,0,0,3,0,9,7,8,2] [] Required := by
  refine priced 7 [(1,p 0x54a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step38092 : Forces 13 101 9 [1,5,0,4,0,0,3,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step79953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79954⟩, True.intro⟩, step79955⟩, step79956⟩, True.intro⟩, step79957⟩, step79958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17076 : Forces 13 101 8 [1,5,0,4,0,0,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step38086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38087⟩, True.intro⟩, step38088⟩, step38089⟩, True.intro⟩, step38090⟩, step38091⟩, True.intro⟩, step38092⟩, True.intro⟩
  decide +kernel

theorem step38093 : Forces 13 101 9 [1,5,0,4,0,0,3,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step38094 : Forces 13 101 9 [1,5,8,4,0,0,3,0,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step140516 : Forces 13 101 11 [1,5,0,4,8,0,3,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step140517 : Forces 13 101 11 [1,5,10,4,8,0,3,0,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step140518 : Forces 13 101 11 [1,5,0,4,8,10,3,0,0,0,7,2] [] Required := by
  refine priced 10003 [(1429,p 0xcb29928388418420a2c418820c2),(1428,p 0xaa64210)] ?_
  decide +kernel

theorem step218171 : Forces 13 101 12 [1,5,0,4,8,0,3,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step218172 : Forces 13 101 12 [1,5,11,4,8,0,3,10,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step218173 : Forces 13 101 12 [1,5,0,4,8,11,3,10,0,0,7,2] [] Required := by
  refine priced 9998 [(833,p 0x32c94940949c4a4c34618830c2),(3334,p 0x2a4a52),(833,p 0x5294)] ?_
  decide +kernel

theorem step218174 : Forces 13 101 12 [1,5,0,4,8,0,3,10,11,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831441882c518828c2),(555,p 0xc98a48a520528e44831439882c518828c2)] ?_
  decide +kernel

theorem step421352 : Forces 13 101 15 [1,5,0,4,8,0,3,10,0,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step421353 : Forces 13 101 15 [1,5,14,4,8,0,3,10,0,11,7,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step439827 : Forces 13 101 16 [1,5,0,4,8,14,3,10,0,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step439828 : Forces 13 101 16 [1,5,15,4,8,14,3,10,0,11,7,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step439829 : Forces 13 101 16 [1,5,0,4,8,14,3,10,15,11,7,2] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step421354 : Forces 13 101 15 [1,5,0,4,8,14,3,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step439827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439830 : Forces 13 101 16 [1,5,0,4,8,0,3,10,14,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step439831 : Forces 13 101 16 [1,5,15,4,8,0,3,10,14,11,7,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step439832 : Forces 13 101 16 [1,5,0,4,8,15,3,10,14,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step421355 : Forces 13 101 15 [1,5,0,4,8,0,3,10,14,11,7,2] [] Required := by
  refine splitGap ?_ step439830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439831⟩, True.intro⟩, True.intro⟩, step439832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382654 : Forces 13 101 14 [1,5,0,4,8,0,3,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step421352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421353⟩, True.intro⟩, True.intro⟩, step421354⟩, True.intro⟩, True.intro⟩, step421355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311310 : Forces 13 101 13 [1,5,0,4,8,0,3,10,0,11,7,2] [] Required := by
  refine advance 6 8 ?_ step382654
  decide +kernel

theorem step218175 : Forces 13 101 12 [1,5,0,4,8,0,3,10,0,11,7,2] [] Required := by
  refine advance 3 5 ?_ step311310
  decide +kernel

theorem step140519 : Forces 13 101 11 [1,5,0,4,8,0,3,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step218171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218172⟩, True.intro⟩, True.intro⟩, step218173⟩, True.intro⟩, True.intro⟩, step218174⟩, step218175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218176 : Forces 13 101 12 [1,5,0,4,8,0,3,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218177 : Forces 13 101 12 [1,5,11,4,8,0,3,0,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step218178 : Forces 13 101 12 [1,5,0,4,8,11,3,0,10,0,7,2] [] Required := by
  refine priced 10005 [(455,p 0xc98a49931071483094144a083c718838c2),(454,p 0x3262924c941c420c2c418820c2),(1364,p 0x5294)] ?_
  decide +kernel

theorem step382655 : Forces 13 101 14 [1,5,0,4,8,0,3,11,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step382656 : Forces 13 101 14 [1,5,13,4,8,0,3,11,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x19314922398a),(1,p 0x19294922398a)] ?_
  decide +kernel

theorem step382657 : Forces 13 101 14 [1,5,0,4,8,13,3,11,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step382658 : Forces 13 101 14 [1,5,0,4,8,0,3,11,10,13,7,2] [] Required := by
  refine priced 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step311311 : Forces 13 101 13 [1,5,0,4,8,0,3,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step382655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382656⟩, True.intro⟩, True.intro⟩, step382657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218179 : Forces 13 101 12 [1,5,0,4,8,0,3,11,10,0,7,2] [] Required := by
  refine advance 3 5 ?_ step311311
  decide +kernel

theorem step382659 : Forces 13 101 14 [1,5,0,4,8,0,3,0,10,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step382660 : Forces 13 101 14 [1,5,13,4,8,0,3,0,10,11,7,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step382661 : Forces 13 101 14 [1,5,0,4,8,13,3,0,10,11,7,2] [] Required := by
  refine collision 3 7 8 11 28 ?_
  decide +kernel

theorem step421356 : Forces 13 101 15 [1,5,0,4,8,0,3,13,10,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step421357 : Forces 13 101 15 [1,5,14,4,8,0,3,13,10,11,7,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step421358 : Forces 13 101 15 [1,5,0,4,8,14,3,13,10,11,7,2] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step382662 : Forces 13 101 14 [1,5,0,4,8,0,3,13,10,11,7,2] [] Required := by
  refine splitGap ?_ step421356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421357⟩, True.intro⟩, True.intro⟩, step421358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311312 : Forces 13 101 13 [1,5,0,4,8,0,3,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step382659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382660⟩, True.intro⟩, True.intro⟩, step382661⟩, True.intro⟩, step382662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218180 : Forces 13 101 12 [1,5,0,4,8,0,3,0,10,11,7,2] [] Required := by
  refine advance 3 5 ?_ step311312
  decide +kernel

theorem step140520 : Forces 13 101 11 [1,5,0,4,8,0,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step218176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218177⟩, True.intro⟩, True.intro⟩, step218178⟩, True.intro⟩, step218179⟩, True.intro⟩, step218180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218181 : Forces 13 101 12 [1,5,0,4,8,0,3,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218182 : Forces 13 101 12 [1,5,11,4,8,0,3,0,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step218183 : Forces 13 101 12 [1,5,0,4,8,11,3,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step382663 : Forces 13 101 14 [1,5,0,4,8,0,3,11,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382664 : Forces 13 101 14 [1,5,13,4,8,0,3,11,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step439833 : Forces 13 101 16 [1,5,0,4,8,13,3,11,0,10,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step439834 : Forces 13 101 16 [1,5,15,4,8,13,3,11,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step439835 : Forces 13 101 16 [1,5,0,4,8,13,3,11,15,10,7,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step421359 : Forces 13 101 15 [1,5,0,4,8,13,3,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step439833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382665 : Forces 13 101 14 [1,5,0,4,8,13,3,11,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step421359
  decide +kernel

theorem step439836 : Forces 13 101 16 [1,5,0,4,8,0,3,11,13,10,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step439837 : Forces 13 101 16 [1,5,15,4,8,0,3,11,13,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step439838 : Forces 13 101 16 [1,5,0,4,8,15,3,11,13,10,7,2] [] Required := by
  refine collision 3 7 8 11 30 ?_
  decide +kernel

theorem step421360 : Forces 13 101 15 [1,5,0,4,8,0,3,11,13,10,7,2] [] Required := by
  refine splitGap ?_ step439836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439837⟩, True.intro⟩, True.intro⟩, step439838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382666 : Forces 13 101 14 [1,5,0,4,8,0,3,11,13,10,7,2] [] Required := by
  refine advance 6 8 ?_ step421360
  decide +kernel

theorem step311313 : Forces 13 101 13 [1,5,0,4,8,0,3,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step382663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382664⟩, True.intro⟩, True.intro⟩, step382665⟩, True.intro⟩, True.intro⟩, step382666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218184 : Forces 13 101 12 [1,5,0,4,8,0,3,11,0,10,7,2] [] Required := by
  refine advance 3 5 ?_ step311313
  decide +kernel

theorem step382667 : Forces 13 101 14 [1,5,0,4,8,0,3,0,11,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step382668 : Forces 13 101 14 [1,5,13,4,8,0,3,0,11,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step382669 : Forces 13 101 14 [1,5,0,4,8,13,3,0,11,10,7,2] [] Required := by
  refine collision 3 7 8 11 28 ?_
  decide +kernel

theorem step421361 : Forces 13 101 15 [1,5,0,4,8,0,3,13,11,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step421362 : Forces 13 101 15 [1,5,14,4,8,0,3,13,11,10,7,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step421363 : Forces 13 101 15 [1,5,0,4,8,14,3,13,11,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step382670 : Forces 13 101 14 [1,5,0,4,8,0,3,13,11,10,7,2] [] Required := by
  refine splitGap ?_ step421361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421362⟩, True.intro⟩, True.intro⟩, step421363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311314 : Forces 13 101 13 [1,5,0,4,8,0,3,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step382667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382668⟩, True.intro⟩, True.intro⟩, step382669⟩, True.intro⟩, step382670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218185 : Forces 13 101 12 [1,5,0,4,8,0,3,0,11,10,7,2] [] Required := by
  refine advance 3 5 ?_ step311314
  decide +kernel

theorem step140521 : Forces 13 101 11 [1,5,0,4,8,0,3,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step218181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218182⟩, True.intro⟩, True.intro⟩, step218183⟩, True.intro⟩, step218184⟩, step218185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79959 : Forces 13 101 10 [1,5,0,4,8,0,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step140516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140517⟩, True.intro⟩, True.intro⟩, step140518⟩, True.intro⟩, step140519⟩, step140520⟩, step140521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38095 : Forces 13 101 9 [1,5,0,4,8,0,3,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step79959
  decide +kernel

theorem step140522 : Forces 13 101 11 [1,5,0,4,0,8,3,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step140523 : Forces 13 101 11 [1,5,10,4,0,8,3,0,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x32aa6420e21061e2948)] ?_
  decide +kernel

theorem step140524 : Forces 13 101 11 [1,5,0,4,10,8,3,0,0,0,7,2] [] Required := by
  refine priced 10003 [(1429,p 0xcb29928388418420a2c418820c2),(1428,p 0xaa64210)] ?_
  decide +kernel

theorem step311315 : Forces 13 101 13 [1,5,0,4,0,8,3,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step311316 : Forces 13 101 13 [1,5,12,4,0,8,3,10,0,0,7,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step311317 : Forces 13 101 13 [1,5,0,4,12,8,3,10,0,0,7,2] [] Required := by
  refine priced 16 [(1,p 0xcb2625031271493094944a4844718838c2),(3,p 0x5294)] ?_
  decide +kernel

theorem step421364 : Forces 13 101 15 [1,5,0,4,0,8,3,10,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step421365 : Forces 13 101 15 [1,5,14,4,0,8,3,10,12,0,7,2] [] Required := by
  refine priced 5 [(1,p 0x1929491e3148)] ?_
  decide +kernel

theorem step421366 : Forces 13 101 15 [1,5,0,4,14,8,3,10,12,0,7,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step421367 : Forces 13 101 15 [1,5,0,4,0,8,3,10,12,14,7,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step382671 : Forces 13 101 14 [1,5,0,4,0,8,3,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step421364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421365⟩, True.intro⟩, step421366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311318 : Forces 13 101 13 [1,5,0,4,0,8,3,10,12,0,7,2] [] Required := by
  refine advance 6 8 ?_ step382671
  decide +kernel

theorem step311319 : Forces 13 101 13 [1,5,0,4,0,8,3,10,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step218186 : Forces 13 101 12 [1,5,0,4,0,8,3,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step311315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311316⟩, True.intro⟩, step311317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311318⟩, step311319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140525 : Forces 13 101 11 [1,5,0,4,0,8,3,10,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step218186
  decide +kernel

theorem step311320 : Forces 13 101 13 [1,5,0,4,0,8,3,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step311321 : Forces 13 101 13 [1,5,12,4,0,8,3,0,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x193149264a0e21061e3148),(1,p 0x192949264a0e21061e3148)] ?_
  decide +kernel

theorem step311322 : Forces 13 101 13 [1,5,0,4,12,8,3,0,10,0,7,2] [] Required := by
  refine priced 4998 [(128,p 0xc98a49931071883094144a083c718838c2),(513,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step382672 : Forces 13 101 14 [1,5,0,4,0,8,3,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step382673 : Forces 13 101 14 [1,5,13,4,0,8,3,12,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step382674 : Forces 13 101 14 [1,5,0,4,13,8,3,12,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step382675 : Forces 13 101 14 [1,5,0,4,0,8,3,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step311323 : Forces 13 101 13 [1,5,0,4,0,8,3,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step382672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382673⟩, True.intro⟩, step382674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382676 : Forces 13 101 14 [1,5,0,4,0,8,3,0,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382677 : Forces 13 101 14 [1,5,13,4,0,8,3,0,10,12,7,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step382678 : Forces 13 101 14 [1,5,0,4,13,8,3,0,10,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step382679 : Forces 13 101 14 [1,5,0,4,0,8,3,13,10,12,7,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step311324 : Forces 13 101 13 [1,5,0,4,0,8,3,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step382676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382677⟩, True.intro⟩, step382678⟩, True.intro⟩, True.intro⟩, step382679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218187 : Forces 13 101 12 [1,5,0,4,0,8,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step311320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311321⟩, True.intro⟩, step311322⟩, True.intro⟩, True.intro⟩, step311323⟩, True.intro⟩, step311324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140526 : Forces 13 101 11 [1,5,0,4,0,8,3,0,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step218187
  decide +kernel

theorem step311325 : Forces 13 101 13 [1,5,0,4,0,8,3,0,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step311326 : Forces 13 101 13 [1,5,12,4,0,8,3,0,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step382680 : Forces 13 101 14 [1,5,0,4,12,8,3,0,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step382681 : Forces 13 101 14 [1,5,13,4,12,8,3,0,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step382682 : Forces 13 101 14 [1,5,0,4,12,8,3,13,0,10,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step382683 : Forces 13 101 14 [1,5,0,4,12,8,3,0,13,10,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step311327 : Forces 13 101 13 [1,5,0,4,12,8,3,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step382680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382682⟩, step382683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382684 : Forces 13 101 14 [1,5,0,4,0,8,3,12,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step382685 : Forces 13 101 14 [1,5,13,4,0,8,3,12,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step382686 : Forces 13 101 14 [1,5,0,4,13,8,3,12,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step382687 : Forces 13 101 14 [1,5,0,4,0,8,3,12,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step311328 : Forces 13 101 13 [1,5,0,4,0,8,3,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step382684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382685⟩, True.intro⟩, step382686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382688 : Forces 13 101 14 [1,5,0,4,0,8,3,0,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382689 : Forces 13 101 14 [1,5,13,4,0,8,3,0,12,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step382690 : Forces 13 101 14 [1,5,0,4,13,8,3,0,12,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step421368 : Forces 13 101 15 [1,5,0,4,0,8,3,13,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step421369 : Forces 13 101 15 [1,5,14,4,0,8,3,13,12,10,7,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step421370 : Forces 13 101 15 [1,5,0,4,14,8,3,13,12,10,7,2] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step382691 : Forces 13 101 14 [1,5,0,4,0,8,3,13,12,10,7,2] [] Required := by
  refine splitGap ?_ step421368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421369⟩, True.intro⟩, step421370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311329 : Forces 13 101 13 [1,5,0,4,0,8,3,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step382688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382689⟩, True.intro⟩, step382690⟩, True.intro⟩, True.intro⟩, step382691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218188 : Forces 13 101 12 [1,5,0,4,0,8,3,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step311325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311326⟩, True.intro⟩, step311327⟩, True.intro⟩, True.intro⟩, step311328⟩, step311329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140527 : Forces 13 101 11 [1,5,0,4,0,8,3,0,0,10,7,2] [] Required := by
  refine advance 5 7 ?_ step218188
  decide +kernel

theorem step79960 : Forces 13 101 10 [1,5,0,4,0,8,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step140522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140523⟩, True.intro⟩, step140524⟩, True.intro⟩, True.intro⟩, step140525⟩, step140526⟩, step140527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38096 : Forces 13 101 9 [1,5,0,4,0,8,3,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step79960
  decide +kernel

end Pure13L101
