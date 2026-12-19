import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8692 : Forces 13 101 7 [1,0,0,0,0,0,4,5,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32625025272689e5962882),(1,p 0x19316a324a5025272279a4922082),(1,p 0xc98b51325281e69638e1882)] ?_
  decide +kernel

theorem step41583 : Forces 13 101 9 [1,6,0,0,0,0,4,5,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step41584 : Forces 13 101 9 [1,6,8,0,0,0,4,5,0,3,0,2] [] Required := by
  refine priced 10001 [(217,p 0x64c5a8c94940a49c8a258a41842082102),(435,p 0x64c5a8a94940a49c8a258a41842082102),(435,p 0x64c5a8a94940a49c89e58a41842082102),(435,p 0x64c5a8a94940949c89e58a41842082102),(869,p 0xc98b5094a47962108),(870,p 0x294a)] ?_
  decide +kernel

theorem step147208 : Forces 13 101 11 [1,6,0,8,0,0,4,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step147209 : Forces 13 101 11 [1,6,10,8,0,0,4,5,0,3,0,2] [] Required := by
  refine priced 10001 [(1429,p 0xc98b51529281293913c52902946),(476,p 0x64c5a8a94940949c89a2948),(476,p 0xc98b5094a47962948),(476,p 0xb5ac294a)] ?_
  decide +kernel

theorem step225304 : Forces 13 101 12 [1,6,0,8,10,0,4,5,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step225305 : Forces 13 101 12 [1,6,11,8,10,0,4,5,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step225306 : Forces 13 101 12 [1,6,0,8,10,11,4,5,0,3,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a8c98940c49c524c34518828c2),(833,p 0x3262d454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step225307 : Forces 13 101 12 [1,6,0,8,10,0,4,5,11,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step318506 : Forces 13 101 13 [1,6,0,8,10,0,4,5,0,3,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step318507 : Forces 13 101 13 [1,6,12,8,10,0,4,5,0,3,11,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step318508 : Forces 13 101 13 [1,6,0,8,10,12,4,5,0,3,11,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step318509 : Forces 13 101 13 [1,6,0,8,10,0,4,5,12,3,11,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step225308 : Forces 13 101 12 [1,6,0,8,10,0,4,5,0,3,11,2] [] Required := by
  refine splitGap ?_ step318506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318507⟩, True.intro⟩, True.intro⟩, step318508⟩, True.intro⟩, True.intro⟩, step318509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147210 : Forces 13 101 11 [1,6,0,8,10,0,4,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step225304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225305⟩, True.intro⟩, True.intro⟩, step225306⟩, True.intro⟩, True.intro⟩, step225307⟩, True.intro⟩, step225308⟩, True.intro⟩
  decide +kernel

theorem step225309 : Forces 13 101 12 [1,6,0,8,0,10,4,5,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step225310 : Forces 13 101 12 [1,6,11,8,0,10,4,5,0,3,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step225311 : Forces 13 101 12 [1,6,0,8,11,10,4,5,0,3,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step225312 : Forces 13 101 12 [1,6,0,8,0,10,4,5,11,3,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step225313 : Forces 13 101 12 [1,6,0,8,0,10,4,5,0,3,11,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step147211 : Forces 13 101 11 [1,6,0,8,0,10,4,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step225309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225310⟩, True.intro⟩, step225311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225312⟩, True.intro⟩, step225313⟩, True.intro⟩
  decide +kernel

theorem step147212 : Forces 13 101 11 [1,6,0,8,0,0,4,5,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step225314 : Forces 13 101 12 [1,6,0,8,0,0,4,5,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step225315 : Forces 13 101 12 [1,6,11,8,0,0,4,5,0,3,10,2] [] Required := by
  refine priced 4 [(1,p 0xa4a47962948),(1,p 0x29291e294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step225316 : Forces 13 101 12 [1,6,0,8,11,0,4,5,0,3,10,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e4c831441882c518828c2),(2308,p 0x631818c6)] ?_
  decide +kernel

theorem step225317 : Forces 13 101 12 [1,6,0,8,0,11,4,5,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step225318 : Forces 13 101 12 [1,6,0,8,0,0,4,5,11,3,10,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step147213 : Forces 13 101 11 [1,6,0,8,0,0,4,5,0,3,10,2] [] Required := by
  refine splitGap ?_ step225314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225315⟩, True.intro⟩, step225316⟩, step225317⟩, True.intro⟩, True.intro⟩, step225318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85964 : Forces 13 101 10 [1,6,0,8,0,0,4,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step147208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147209⟩, True.intro⟩, step147210⟩, step147211⟩, True.intro⟩, True.intro⟩, step147212⟩, True.intro⟩, step147213⟩, True.intro⟩
  decide +kernel

theorem step41585 : Forces 13 101 9 [1,6,0,8,0,0,4,5,0,3,0,2] [] Required := by
  refine advance 6 8 ?_ step85964
  decide +kernel

theorem step147214 : Forces 13 101 11 [1,6,0,0,8,0,4,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step225319 : Forces 13 101 12 [1,6,10,0,8,0,4,5,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step225320 : Forces 13 101 12 [1,6,10,11,8,0,4,5,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0x3262d464a4a0524e4483143988)] ?_
  decide +kernel

theorem step225321 : Forces 13 101 12 [1,6,10,0,8,11,4,5,0,3,0,2] [] Required := by
  refine priced 5001 [(469,p 0x64c5a8a94940a49c68a41842082102),(156,p 0x19316a2a52502927162106),(625,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step225322 : Forces 13 101 12 [1,6,10,0,8,0,4,5,11,3,0,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step225323 : Forces 13 101 12 [1,6,10,0,8,0,4,5,0,3,11,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step147215 : Forces 13 101 11 [1,6,10,0,8,0,4,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step225319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225320⟩, True.intro⟩, step225321⟩, True.intro⟩, True.intro⟩, step225322⟩, True.intro⟩, step225323⟩, True.intro⟩
  decide +kernel

theorem step225324 : Forces 13 101 12 [1,6,0,10,8,0,4,5,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step225325 : Forces 13 101 12 [1,6,11,10,8,0,4,5,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step225326 : Forces 13 101 12 [1,6,0,10,8,11,4,5,0,3,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a8c98940c49c524c34518828c2),(833,p 0x3262d454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step225327 : Forces 13 101 12 [1,6,0,10,8,0,4,5,11,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step318510 : Forces 13 101 13 [1,6,0,10,8,0,4,5,0,3,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step318511 : Forces 13 101 13 [1,6,12,10,8,0,4,5,0,3,11,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step318512 : Forces 13 101 13 [1,6,0,10,8,12,4,5,0,3,11,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step318513 : Forces 13 101 13 [1,6,0,10,8,0,4,5,12,3,11,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step225328 : Forces 13 101 12 [1,6,0,10,8,0,4,5,0,3,11,2] [] Required := by
  refine splitGap ?_ step318510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318511⟩, True.intro⟩, True.intro⟩, step318512⟩, True.intro⟩, True.intro⟩, step318513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147216 : Forces 13 101 11 [1,6,0,10,8,0,4,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step225324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225325⟩, True.intro⟩, True.intro⟩, step225326⟩, True.intro⟩, True.intro⟩, step225327⟩, True.intro⟩, step225328⟩, True.intro⟩
  decide +kernel

theorem step147217 : Forces 13 101 11 [1,6,0,0,8,10,4,5,0,3,0,2] [] Required := by
  refine priced 9998 [(270,p 0x3262d464c4a0624e312614929344718838c2),(135,p 0x3262d464c4a0624e29261492913c618828c2),(1352,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step147218 : Forces 13 101 11 [1,6,0,0,8,0,4,5,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step225329 : Forces 13 101 12 [1,6,0,0,8,0,4,5,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step424286 : Forces 13 101 15 [1,6,11,0,8,0,4,5,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step448273 : Forces 13 101 17 [1,6,11,14,8,0,4,5,0,3,10,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448274 : Forces 13 101 17 [1,6,11,14,8,16,4,5,0,3,10,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step448275 : Forces 13 101 17 [1,6,11,14,8,0,4,5,16,3,10,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step441345 : Forces 13 101 16 [1,6,11,14,8,0,4,5,0,3,10,2] [] Required := by
  refine splitGap ?_ step448273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448274⟩, True.intro⟩, True.intro⟩, step448275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424287 : Forces 13 101 15 [1,6,11,14,8,0,4,5,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441345
  decide +kernel

theorem step424288 : Forces 13 101 15 [1,6,11,0,8,14,4,5,0,3,10,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step424289 : Forces 13 101 15 [1,6,11,0,8,0,4,5,14,3,10,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step387499 : Forces 13 101 14 [1,6,11,0,8,0,4,5,0,3,10,2] [] Required := by
  refine splitGap ?_ step424286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424287⟩, True.intro⟩, step424288⟩, True.intro⟩, True.intro⟩, step424289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318514 : Forces 13 101 13 [1,6,11,0,8,0,4,5,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387499
  decide +kernel

theorem step225330 : Forces 13 101 12 [1,6,11,0,8,0,4,5,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318514
  decide +kernel

theorem step225331 : Forces 13 101 12 [1,6,0,11,8,0,4,5,0,3,10,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e4c831441882c518828c2),(2308,p 0x631818c6)] ?_
  decide +kernel

theorem step225332 : Forces 13 101 12 [1,6,0,0,8,11,4,5,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step225333 : Forces 13 101 12 [1,6,0,0,8,0,4,5,11,3,10,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step147219 : Forces 13 101 11 [1,6,0,0,8,0,4,5,0,3,10,2] [] Required := by
  refine splitGap ?_ step225329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225330⟩, step225331⟩, True.intro⟩, step225332⟩, True.intro⟩, True.intro⟩, step225333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85965 : Forces 13 101 10 [1,6,0,0,8,0,4,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step147214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147215⟩, step147216⟩, True.intro⟩, step147217⟩, True.intro⟩, True.intro⟩, step147218⟩, True.intro⟩, step147219⟩, True.intro⟩
  decide +kernel

theorem step41586 : Forces 13 101 9 [1,6,0,0,8,0,4,5,0,3,0,2] [] Required := by
  refine advance 6 8 ?_ step85965
  decide +kernel

theorem step41587 : Forces 13 101 9 [1,6,0,0,0,8,4,5,0,3,0,2] [] Required := by
  refine priced 10004 [(610,p 0x64c5a8c98940c49c524c45134518828c2),(244,p 0x3262d454a4a04a4e44d24418820c2),(244,p 0x64c5a84a5234b24318818c2),(487,p 0x3262d42c91c318818c2)] ?_
  decide +kernel

theorem step41588 : Forces 13 101 9 [1,6,0,0,0,0,4,5,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step41589 : Forces 13 101 9 [1,6,0,0,0,0,4,5,0,3,8,2] [] Required := by
  refine priced 2 [(1,p 0x29291a59218c6),(1,p 0x1a59218c6)] ?_
  decide +kernel

theorem step18853 : Forces 13 101 8 [1,6,0,0,0,0,4,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step41583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41584⟩, step41585⟩, step41586⟩, step41587⟩, True.intro⟩, True.intro⟩, step41588⟩, True.intro⟩, step41589⟩, True.intro⟩
  decide +kernel

theorem step8693 : Forces 13 101 7 [1,6,0,0,0,0,4,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18853
  decide +kernel

theorem step18854 : Forces 13 101 8 [1,0,6,0,0,0,4,5,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f1483162882),(1,p 0xc98b51925281293913cd1083122082),(1,p 0x19316a264a503cd14840e1882)] ?_
  decide +kernel

theorem step18855 : Forces 13 101 8 [1,7,6,0,0,0,4,5,0,3,0,2] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c94940a49c8a258a41842082102),(1111,p 0x64c5a8a94940949c89e58a41842082102),(223,p 0x19316a2a52502527227962106),(666,p 0xc98b5094a47962108)] ?_
  decide +kernel

theorem step18856 : Forces 13 101 8 [1,0,6,7,0,0,4,5,0,3,0,2] [] Required := by
  refine priced 9998 [(549,p 0x64c5a8c98940c49caa241481ca3162882),(55,p 0x64c5a8c94940a49c89a294814a3122082),(275,p 0x3262d45494a089a294814a3122082),(247,p 0x64c5a8525244d14a4122082),(275,p 0x64c5a852523cb14a4122082),(247,p 0x3262d414a50a1082)] ?_
  decide +kernel

theorem step41590 : Forces 13 101 9 [1,0,6,0,7,0,4,5,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step41591 : Forces 13 101 9 [1,8,6,0,7,0,4,5,0,3,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step41592 : Forces 13 101 9 [1,0,6,8,7,0,4,5,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step41593 : Forces 13 101 9 [1,0,6,0,7,8,4,5,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41594 : Forces 13 101 9 [1,0,6,0,7,0,4,5,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step41595 : Forces 13 101 9 [1,0,6,0,7,0,4,5,0,3,8,2] [] Required := by
  refine priced 200 [(1,p 0xc98940c49ca9262911c83162882),(5,p 0xc98940c49c990628f1883162882),(12,p 0xc98940a49c890628f1883162882),(28,p 0x18c60a1082)] ?_
  decide +kernel

theorem step18857 : Forces 13 101 8 [1,0,6,0,7,0,4,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step41590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41591⟩, True.intro⟩, step41592⟩, True.intro⟩, step41593⟩, True.intro⟩, True.intro⟩, step41594⟩, True.intro⟩, step41595⟩, True.intro⟩
  decide +kernel

theorem step18858 : Forces 13 101 8 [1,0,6,0,0,7,4,5,0,3,0,2] [] Required := by
  refine priced 10000 [(147,p 0x64c5a8c98940c49c624c45120831e3882),(147,p 0x64c5a8c98940c49c624c45120831a3082),(147,p 0x64c5a8c98940a49c524c45120831a3082),(735,p 0x19316a2a525034910830e1882),(589,p 0x64c5a84a5234910830e1882)] ?_
  decide +kernel

theorem step18859 : Forces 13 101 8 [1,0,6,0,0,0,4,5,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f1483162882),(1,p 0x19316a18b4913cd1083122082),(1,p 0x3262d43cd14840e1882)] ?_
  decide +kernel

theorem step18860 : Forces 13 101 8 [1,0,6,0,0,0,4,5,0,3,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step8694 : Forces 13 101 7 [1,0,6,0,0,0,4,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step18854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18855⟩, True.intro⟩, step18856⟩, step18857⟩, step18858⟩, True.intro⟩, True.intro⟩, step18859⟩, True.intro⟩, step18860⟩, True.intro⟩
  decide +kernel

theorem step18861 : Forces 13 101 8 [1,0,0,6,0,0,4,5,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931281293934472905962882),(1,p 0xc98b51925281293913c62904922082),(1,p 0x64c5a8992940f34529038e1882)] ?_
  decide +kernel

theorem step147220 : Forces 13 101 11 [1,7,0,6,0,0,4,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step147221 : Forces 13 101 11 [1,7,10,6,0,0,4,5,0,3,0,2] [] Required := by
  refine priced 10001 [(1429,p 0xc98b51529281293913c52902946),(476,p 0x64c5a8a94940949c89a2948),(476,p 0xc98b5094a47962948),(476,p 0xb5ac294a)] ?_
  decide +kernel

theorem step147222 : Forces 13 101 11 [1,7,0,6,10,0,4,5,0,3,0,2] [] Required := by
  refine priced 40 [(4,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x19316a22318a24318818c2)] ?_
  decide +kernel

theorem step147223 : Forces 13 101 11 [1,7,0,6,0,10,4,5,0,3,0,2] [] Required := by
  refine priced 4999 [(357,p 0x3262d464c4a0624e29262241483c518828c2),(45,p 0x19316a1a294824318818c2),(223,p 0x64c5a8294a24318818c2)] ?_
  decide +kernel

theorem step147224 : Forces 13 101 11 [1,7,0,6,0,0,4,5,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step225334 : Forces 13 101 12 [1,7,0,6,0,0,4,5,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step225335 : Forces 13 101 12 [1,7,11,6,0,0,4,5,0,3,10,2] [] Required := by
  refine priced 3 [(1,p 0x5494a08962948)] ?_
  decide +kernel

theorem step225336 : Forces 13 101 12 [1,7,0,6,11,0,4,5,0,3,10,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e4c831441882c518828c2),(2308,p 0x631818c6)] ?_
  decide +kernel

theorem step225337 : Forces 13 101 12 [1,7,0,6,0,11,4,5,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step225338 : Forces 13 101 12 [1,7,0,6,0,0,4,5,11,3,10,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step147225 : Forces 13 101 11 [1,7,0,6,0,0,4,5,0,3,10,2] [] Required := by
  refine splitGap ?_ step225334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225335⟩, True.intro⟩, step225336⟩, step225337⟩, True.intro⟩, True.intro⟩, step225338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85966 : Forces 13 101 10 [1,7,0,6,0,0,4,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step147220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147221⟩, True.intro⟩, step147222⟩, step147223⟩, True.intro⟩, True.intro⟩, step147224⟩, True.intro⟩, step147225⟩, True.intro⟩
  decide +kernel

theorem step41596 : Forces 13 101 9 [1,7,0,6,0,0,4,5,0,3,0,2] [] Required := by
  refine advance 6 8 ?_ step85966
  decide +kernel

theorem step18862 : Forces 13 101 8 [1,7,0,6,0,0,4,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41596
  decide +kernel

theorem step18863 : Forces 13 101 8 [1,0,7,6,0,0,4,5,0,3,0,2] [] Required := by
  refine priced 9998 [(549,p 0x64c5a8c98940c49caa241481ca3162882),(55,p 0x64c5a8c94940a49c89a294814a3122082),(275,p 0x3262d45494a089a294814a3122082),(247,p 0x64c5a8525244d14a4122082),(275,p 0x64c5a852523cb14a4122082),(247,p 0x3262d414a50a1082)] ?_
  decide +kernel

theorem step18864 : Forces 13 101 8 [1,0,0,6,7,0,4,5,0,3,0,2] [] Required := by
  refine priced 10004 [(264,p 0x64c5a8c98940c49ca9062883107962882),(88,p 0x64c5a8c96940a49c89062883107962882),(264,p 0x64c5a8c96940a49c89062883106962882),(35,p 0x64c5a8c96940a49c88e62863105962882),(353,p 0x64c5a8c94940a49c88e62863105962882),(633,p 0x3262d418c60a1082)] ?_
  decide +kernel

theorem step18865 : Forces 13 101 8 [1,0,0,6,0,7,4,5,0,3,0,2] [] Required := by
  refine priced 10001 [(635,p 0x64c5a8c98940b49c524c4482906962882),(198,p 0x19316a2a52503c62904922082),(119,p 0x19316a2a4a503c62904922082),(199,p 0x19316a2a4a503462904922082),(555,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step18866 : Forces 13 101 8 [1,0,0,6,0,0,4,5,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b4134472905962882),(1,p 0x19316a18b4913c62904922082),(1,p 0xc98b50f34529038e1882)] ?_
  decide +kernel

theorem step18867 : Forces 13 101 8 [1,0,0,6,0,0,4,5,0,3,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step8695 : Forces 13 101 7 [1,0,0,6,0,0,4,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step18861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18862⟩, step18863⟩, True.intro⟩, step18864⟩, step18865⟩, True.intro⟩, True.intro⟩, step18866⟩, True.intro⟩, step18867⟩, True.intro⟩
  decide +kernel

theorem step18868 : Forces 13 101 8 [1,0,0,0,6,0,4,5,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939320c51e5962882),(1,p 0xc98b51925281293911cc51a4922082),(1,p 0x64c5a8992940f18c51638e1882)] ?_
  decide +kernel

theorem step147226 : Forces 13 101 11 [1,7,0,0,6,0,4,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step225339 : Forces 13 101 12 [1,7,10,0,6,0,4,5,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step225340 : Forces 13 101 12 [1,7,10,11,6,0,4,5,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step225341 : Forces 13 101 12 [1,7,10,0,6,11,4,5,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step225342 : Forces 13 101 12 [1,7,10,0,6,0,4,5,11,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step318515 : Forces 13 101 13 [1,7,10,0,6,0,4,5,0,3,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step318516 : Forces 13 101 13 [1,7,10,12,6,0,4,5,0,3,11,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step318517 : Forces 13 101 13 [1,7,10,0,6,12,4,5,0,3,11,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step318518 : Forces 13 101 13 [1,7,10,0,6,0,4,5,12,3,11,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step225343 : Forces 13 101 12 [1,7,10,0,6,0,4,5,0,3,11,2] [] Required := by
  refine splitGap ?_ step318515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318516⟩, True.intro⟩, step318517⟩, True.intro⟩, True.intro⟩, step318518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147227 : Forces 13 101 11 [1,7,10,0,6,0,4,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step225339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225340⟩, True.intro⟩, step225341⟩, True.intro⟩, True.intro⟩, step225342⟩, True.intro⟩, step225343⟩, True.intro⟩
  decide +kernel

theorem step147228 : Forces 13 101 11 [1,7,0,10,6,0,4,5,0,3,0,2] [] Required := by
  refine priced 40 [(4,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x19316a22318a24318818c2)] ?_
  decide +kernel

theorem step147229 : Forces 13 101 11 [1,7,0,0,6,10,4,5,0,3,0,2] [] Required := by
  refine priced 9998 [(270,p 0x3262d464c4a0624e312614929344718838c2),(135,p 0x3262d464c4a0624e29261492913c618828c2),(1352,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step147230 : Forces 13 101 11 [1,7,0,0,6,0,4,5,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step225344 : Forces 13 101 12 [1,7,0,0,6,0,4,5,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step424290 : Forces 13 101 15 [1,7,11,0,6,0,4,5,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step448276 : Forces 13 101 17 [1,7,11,14,6,0,4,5,0,3,10,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448277 : Forces 13 101 17 [1,7,11,14,6,16,4,5,0,3,10,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step448278 : Forces 13 101 17 [1,7,11,14,6,0,4,5,16,3,10,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step441346 : Forces 13 101 16 [1,7,11,14,6,0,4,5,0,3,10,2] [] Required := by
  refine splitGap ?_ step448276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448277⟩, True.intro⟩, True.intro⟩, step448278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424291 : Forces 13 101 15 [1,7,11,14,6,0,4,5,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441346
  decide +kernel

theorem step424292 : Forces 13 101 15 [1,7,11,0,6,14,4,5,0,3,10,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step424293 : Forces 13 101 15 [1,7,11,0,6,0,4,5,14,3,10,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step387500 : Forces 13 101 14 [1,7,11,0,6,0,4,5,0,3,10,2] [] Required := by
  refine splitGap ?_ step424290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424291⟩, True.intro⟩, step424292⟩, True.intro⟩, True.intro⟩, step424293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318519 : Forces 13 101 13 [1,7,11,0,6,0,4,5,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387500
  decide +kernel

theorem step225345 : Forces 13 101 12 [1,7,11,0,6,0,4,5,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318519
  decide +kernel

theorem step225346 : Forces 13 101 12 [1,7,0,11,6,0,4,5,0,3,10,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e4c831441882c518828c2),(2308,p 0x631818c6)] ?_
  decide +kernel

theorem step225347 : Forces 13 101 12 [1,7,0,0,6,11,4,5,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step225348 : Forces 13 101 12 [1,7,0,0,6,0,4,5,11,3,10,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step147231 : Forces 13 101 11 [1,7,0,0,6,0,4,5,0,3,10,2] [] Required := by
  refine splitGap ?_ step225344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225345⟩, step225346⟩, True.intro⟩, step225347⟩, True.intro⟩, True.intro⟩, step225348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85967 : Forces 13 101 10 [1,7,0,0,6,0,4,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step147226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147227⟩, step147228⟩, True.intro⟩, step147229⟩, True.intro⟩, True.intro⟩, step147230⟩, True.intro⟩, step147231⟩, True.intro⟩
  decide +kernel

theorem step41597 : Forces 13 101 9 [1,7,0,0,6,0,4,5,0,3,0,2] [] Required := by
  refine advance 6 8 ?_ step85967
  decide +kernel

theorem step18869 : Forces 13 101 8 [1,7,0,0,6,0,4,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41597
  decide +kernel

theorem step41598 : Forces 13 101 9 [1,0,7,0,6,0,4,5,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step41599 : Forces 13 101 9 [1,8,7,0,6,0,4,5,0,3,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step41600 : Forces 13 101 9 [1,0,7,8,6,0,4,5,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step41601 : Forces 13 101 9 [1,0,7,0,6,8,4,5,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41602 : Forces 13 101 9 [1,0,7,0,6,0,4,5,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step41603 : Forces 13 101 9 [1,0,7,0,6,0,4,5,0,3,8,2] [] Required := by
  refine priced 200 [(1,p 0xc98940c49ca9262911c83162882),(5,p 0xc98940c49c990628f1883162882),(12,p 0xc98940a49c890628f1883162882),(28,p 0x18c60a1082)] ?_
  decide +kernel

theorem step18870 : Forces 13 101 8 [1,0,7,0,6,0,4,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step41598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41599⟩, True.intro⟩, step41600⟩, True.intro⟩, step41601⟩, True.intro⟩, True.intro⟩, step41602⟩, True.intro⟩, step41603⟩, True.intro⟩
  decide +kernel

theorem step18871 : Forces 13 101 8 [1,0,0,7,6,0,4,5,0,3,0,2] [] Required := by
  refine priced 10004 [(264,p 0x64c5a8c98940c49ca9062883107962882),(88,p 0x64c5a8c96940a49c89062883107962882),(264,p 0x64c5a8c96940a49c89062883106962882),(35,p 0x64c5a8c96940a49c88e62863105962882),(353,p 0x64c5a8c94940a49c88e62863105962882),(633,p 0x3262d418c60a1082)] ?_
  decide +kernel

theorem step18872 : Forces 13 101 8 [1,0,0,0,6,7,4,5,0,3,0,2] [] Required := by
  refine priced 9998 [(333,p 0x64c5a8c98940c49c624c31252a89e3882),(1334,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step18873 : Forces 13 101 8 [1,0,0,0,6,0,4,5,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41320c51e5962882),(1,p 0x19316a18b4911cc51a4922082),(1,p 0xc98b50f18c51638e1882)] ?_
  decide +kernel

theorem step18874 : Forces 13 101 8 [1,0,0,0,6,0,4,5,0,3,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step8696 : Forces 13 101 7 [1,0,0,0,6,0,4,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step18868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18869⟩, step18870⟩, step18871⟩, True.intro⟩, step18872⟩, True.intro⟩, True.intro⟩, step18873⟩, True.intro⟩, step18874⟩, True.intro⟩
  decide +kernel

theorem step8697 : Forces 13 101 7 [1,0,0,0,0,6,4,5,0,3,0,2] [] Required := by
  refine priced 10003 [(380,p 0xc98b519312818938c498aa289e3882),(316,p 0xc98b519292814938a49889a4922082),(380,p 0x64c5a859248e1882),(127,p 0x64c5a859238a1082),(379,p 0x19316a1238a1082)] ?_
  decide +kernel

theorem step8698 : Forces 13 101 7 [1,0,0,0,0,0,4,5,6,3,0,2] [] Required := by
  refine collision 6 8 8 10 9 ?_
  decide +kernel

theorem step8699 : Forces 13 101 7 [1,0,0,0,0,0,4,5,0,3,6,2] [] Required := by
  refine collision 6 8 9 11 9 ?_
  decide +kernel

theorem step3287 : Forces 13 101 6 [1,0,0,0,0,0,4,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step8692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8693⟩, step8694⟩, step8695⟩, step8696⟩, step8697⟩, True.intro⟩, True.intro⟩, step8698⟩, True.intro⟩, step8699⟩, True.intro⟩
  decide +kernel

theorem step3288 : Forces 13 101 6 [1,0,0,0,0,0,4,0,5,3,0,2] [] Required := by
  refine priced 10002 [(254,p 0x19316a18b49931072a99e7962882),(355,p 0x19316a18b49529072279e5922082),(76,p 0x19316a18b49529071e79e5922082),(356,p 0x19316a18b49325071e79a4922082),(456,p 0x19316a18b49325071e79648e1882),(77,p 0x3c529438e1882)] ?_
  decide +kernel

end Pure13L101
