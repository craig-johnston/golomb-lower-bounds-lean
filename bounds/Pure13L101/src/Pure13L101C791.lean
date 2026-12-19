import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31793 : Forces 13 101 9 [1,3,0,5,0,0,7,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step31794 : Forces 13 101 9 [1,3,8,5,0,0,7,6,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step31795 : Forces 13 101 9 [1,3,0,5,8,0,7,6,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step67418 : Forces 13 101 10 [1,3,0,5,0,8,7,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step67419 : Forces 13 101 10 [1,3,9,5,0,8,7,6,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step67420 : Forces 13 101 10 [1,3,0,5,9,8,7,6,0,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x32cb2625031271493094944a4844818840c2),(555,p 0xcb2c98940949c4a4c2c518828c2),(1389,p 0x325294)] ?_
  decide +kernel

theorem step67421 : Forces 13 101 10 [1,3,0,5,0,8,7,6,9,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step123306 : Forces 13 101 11 [1,3,0,5,0,8,7,6,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step123307 : Forces 13 101 11 [1,3,10,5,0,8,7,6,0,9,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step123308 : Forces 13 101 11 [1,3,0,5,10,8,7,6,0,9,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step123309 : Forces 13 101 11 [1,3,0,5,0,8,7,6,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step123310 : Forces 13 101 11 [1,3,0,5,0,8,7,6,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step67422 : Forces 13 101 10 [1,3,0,5,0,8,7,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step123306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123307⟩, True.intro⟩, step123308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123309⟩, True.intro⟩, step123310⟩, True.intro⟩
  decide +kernel

theorem step123311 : Forces 13 101 11 [1,3,0,5,0,8,7,6,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step123312 : Forces 13 101 11 [1,3,10,5,0,8,7,6,0,0,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step123313 : Forces 13 101 11 [1,3,0,5,10,8,7,6,0,0,9,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step286325 : Forces 13 101 13 [1,3,0,5,0,8,7,6,10,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286326 : Forces 13 101 13 [1,3,12,5,0,8,7,6,10,0,9,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step286327 : Forces 13 101 13 [1,3,0,5,12,8,7,6,10,0,9,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520528e34618830c2),(454,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step286328 : Forces 13 101 13 [1,3,0,5,0,8,7,6,10,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step196943 : Forces 13 101 12 [1,3,0,5,0,8,7,6,10,0,9,2] [] Required := by
  refine splitGap ?_ step286325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286326⟩, True.intro⟩, step286327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123314 : Forces 13 101 11 [1,3,0,5,0,8,7,6,10,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196943
  decide +kernel

theorem step123315 : Forces 13 101 11 [1,3,0,5,0,8,7,6,0,10,9,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step67423 : Forces 13 101 10 [1,3,0,5,0,8,7,6,0,0,9,2] [] Required := by
  refine splitGap ?_ step123311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123312⟩, True.intro⟩, step123313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123314⟩, step123315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31796 : Forces 13 101 9 [1,3,0,5,0,8,7,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step67418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67419⟩, True.intro⟩, step67420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67421⟩, step67422⟩, step67423⟩, True.intro⟩
  decide +kernel

theorem step67424 : Forces 13 101 10 [1,3,0,5,0,0,7,6,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step67425 : Forces 13 101 10 [1,3,9,5,0,0,7,6,8,0,0,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step67426 : Forces 13 101 10 [1,3,0,5,9,0,7,6,8,0,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step123316 : Forces 13 101 11 [1,3,0,5,0,9,7,6,8,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step123317 : Forces 13 101 11 [1,3,10,5,0,9,7,6,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step123318 : Forces 13 101 11 [1,3,0,5,10,9,7,6,8,0,0,2] [] Required := by
  refine priced 10000 [(294,p 0x32c98a48c520528e34518828c2),(588,p 0x1964c5245a902c518828c2),(589,p 0xcb252921c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step123319 : Forces 13 101 11 [1,3,0,5,0,9,7,6,8,10,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step196944 : Forces 13 101 12 [1,3,0,5,0,9,7,6,8,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step196945 : Forces 13 101 12 [1,3,11,5,0,9,7,6,8,0,10,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step196946 : Forces 13 101 12 [1,3,0,5,11,9,7,6,8,0,10,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step196947 : Forces 13 101 12 [1,3,0,5,0,9,7,6,8,11,10,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step123320 : Forces 13 101 11 [1,3,0,5,0,9,7,6,8,0,10,2] [] Required := by
  refine splitGap ?_ step196944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196945⟩, True.intro⟩, step196946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67427 : Forces 13 101 10 [1,3,0,5,0,9,7,6,8,0,0,2] [] Required := by
  refine splitGap ?_ step123316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123317⟩, True.intro⟩, step123318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123319⟩, step123320⟩, True.intro⟩
  decide +kernel

theorem step67428 : Forces 13 101 10 [1,3,0,5,0,0,7,6,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step123321 : Forces 13 101 11 [1,3,0,5,0,0,7,6,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step123322 : Forces 13 101 11 [1,3,10,5,0,0,7,6,8,0,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step123323 : Forces 13 101 11 [1,3,0,5,10,0,7,6,8,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step286329 : Forces 13 101 13 [1,3,0,5,0,10,7,6,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286330 : Forces 13 101 13 [1,3,12,5,0,10,7,6,8,0,9,2] [] Required := by
  refine collision 0 4 6 9 21 ?_
  decide +kernel

theorem step286331 : Forces 13 101 13 [1,3,0,5,12,10,7,6,8,0,9,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step286332 : Forces 13 101 13 [1,3,0,5,0,10,7,6,8,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step196948 : Forces 13 101 12 [1,3,0,5,0,10,7,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step286329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286330⟩, True.intro⟩, step286331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123324 : Forces 13 101 11 [1,3,0,5,0,10,7,6,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196948
  decide +kernel

theorem step123325 : Forces 13 101 11 [1,3,0,5,0,0,7,6,8,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step67429 : Forces 13 101 10 [1,3,0,5,0,0,7,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step123321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123322⟩, True.intro⟩, step123323⟩, step123324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31797 : Forces 13 101 9 [1,3,0,5,0,0,7,6,8,0,0,2] [] Required := by
  refine splitGap ?_ step67424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67425⟩, True.intro⟩, step67426⟩, step67427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67428⟩, step67429⟩, True.intro⟩
  decide +kernel

theorem step67430 : Forces 13 101 10 [1,3,0,5,0,0,7,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step67431 : Forces 13 101 10 [1,3,9,5,0,0,7,6,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step123326 : Forces 13 101 11 [1,3,0,5,9,0,7,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123327 : Forces 13 101 11 [1,3,10,5,9,0,7,6,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step123328 : Forces 13 101 11 [1,3,0,5,9,10,7,6,0,8,0,2] [] Required := by
  refine priced 9996 [(345,p 0x64c5a8c98940a49c4a4c34518828c2),(345,p 0x64c5a8c94940a49c4a4c34518828c2),(344,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step123329 : Forces 13 101 11 [1,3,0,5,9,0,7,6,10,8,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step196949 : Forces 13 101 12 [1,3,0,5,9,0,7,6,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step196950 : Forces 13 101 12 [1,3,11,5,9,0,7,6,0,8,10,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step196951 : Forces 13 101 12 [1,3,0,5,9,11,7,6,0,8,10,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step196952 : Forces 13 101 12 [1,3,0,5,9,0,7,6,11,8,10,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(278,p 0x44731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step123330 : Forces 13 101 11 [1,3,0,5,9,0,7,6,0,8,10,2] [] Required := by
  refine splitGap ?_ step196949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196950⟩, True.intro⟩, True.intro⟩, step196951⟩, True.intro⟩, True.intro⟩, step196952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67432 : Forces 13 101 10 [1,3,0,5,9,0,7,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step123326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123327⟩, True.intro⟩, True.intro⟩, step123328⟩, True.intro⟩, True.intro⟩, step123329⟩, True.intro⟩, step123330⟩, True.intro⟩
  decide +kernel

theorem step123331 : Forces 13 101 11 [1,3,0,5,0,9,7,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step123332 : Forces 13 101 11 [1,3,10,5,0,9,7,6,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step123333 : Forces 13 101 11 [1,3,0,5,10,9,7,6,0,8,0,2] [] Required := by
  refine priced 9996 [(345,p 0x64c5a8c98940a49c4a4c34518828c2),(345,p 0x64c5a8c94940a49c4a4c34518828c2),(344,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step123334 : Forces 13 101 11 [1,3,0,5,0,9,7,6,10,8,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step196953 : Forces 13 101 12 [1,3,0,5,0,9,7,6,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step196954 : Forces 13 101 12 [1,3,11,5,0,9,7,6,0,8,10,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step196955 : Forces 13 101 12 [1,3,0,5,11,9,7,6,0,8,10,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step196956 : Forces 13 101 12 [1,3,0,5,0,9,7,6,11,8,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step123335 : Forces 13 101 11 [1,3,0,5,0,9,7,6,0,8,10,2] [] Required := by
  refine splitGap ?_ step196953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196954⟩, True.intro⟩, step196955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67433 : Forces 13 101 10 [1,3,0,5,0,9,7,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step123331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123332⟩, True.intro⟩, step123333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123334⟩, True.intro⟩, step123335⟩, True.intro⟩
  decide +kernel

theorem step67434 : Forces 13 101 10 [1,3,0,5,0,0,7,6,9,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x19316a18b48c5a09a239482c518828c2),(666,p 0xc98b50c5a489e314824418820c2)] ?_
  decide +kernel

theorem step123336 : Forces 13 101 11 [1,3,0,5,0,0,7,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step123337 : Forces 13 101 11 [1,3,10,5,0,0,7,6,0,8,9,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step286333 : Forces 13 101 13 [1,3,0,5,10,0,7,6,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step286334 : Forces 13 101 13 [1,3,12,5,10,0,7,6,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step286335 : Forces 13 101 13 [1,3,0,5,10,12,7,6,0,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step286336 : Forces 13 101 13 [1,3,0,5,10,0,7,6,12,8,9,2] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step196957 : Forces 13 101 12 [1,3,0,5,10,0,7,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step286333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286334⟩, True.intro⟩, True.intro⟩, step286335⟩, True.intro⟩, True.intro⟩, step286336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123338 : Forces 13 101 11 [1,3,0,5,10,0,7,6,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step196957
  decide +kernel

theorem step123339 : Forces 13 101 11 [1,3,0,5,0,10,7,6,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step123340 : Forces 13 101 11 [1,3,0,5,0,0,7,6,10,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step67435 : Forces 13 101 10 [1,3,0,5,0,0,7,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step123336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123337⟩, True.intro⟩, step123338⟩, step123339⟩, True.intro⟩, True.intro⟩, step123340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31798 : Forces 13 101 9 [1,3,0,5,0,0,7,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step67430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67431⟩, True.intro⟩, step67432⟩, step67433⟩, True.intro⟩, True.intro⟩, step67434⟩, True.intro⟩, step67435⟩, True.intro⟩
  decide +kernel

theorem step67436 : Forces 13 101 10 [1,3,0,5,0,0,7,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step67437 : Forces 13 101 10 [1,3,9,5,0,0,7,6,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step196958 : Forces 13 101 12 [1,3,0,5,9,0,7,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step196959 : Forces 13 101 12 [1,3,11,5,9,0,7,6,0,0,8,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step286337 : Forces 13 101 13 [1,3,0,5,9,11,7,6,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step286338 : Forces 13 101 13 [1,3,12,5,9,11,7,6,0,0,8,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step286339 : Forces 13 101 13 [1,3,0,5,9,11,7,6,12,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step286340 : Forces 13 101 13 [1,3,0,5,9,11,7,6,0,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step196960 : Forces 13 101 12 [1,3,0,5,9,11,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step286337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286339⟩, step286340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286341 : Forces 13 101 13 [1,3,0,5,9,0,7,6,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286342 : Forces 13 101 13 [1,3,12,5,9,0,7,6,11,0,8,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step286343 : Forces 13 101 13 [1,3,0,5,9,12,7,6,11,0,8,2] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step286344 : Forces 13 101 13 [1,3,0,5,9,0,7,6,11,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step196961 : Forces 13 101 12 [1,3,0,5,9,0,7,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step286341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286342⟩, True.intro⟩, True.intro⟩, step286343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286345 : Forces 13 101 13 [1,3,0,5,9,0,7,6,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step286346 : Forces 13 101 13 [1,3,12,5,9,0,7,6,0,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286347 : Forces 13 101 13 [1,3,0,5,9,12,7,6,0,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step286348 : Forces 13 101 13 [1,3,0,5,9,0,7,6,12,11,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step196962 : Forces 13 101 12 [1,3,0,5,9,0,7,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step286345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286346⟩, True.intro⟩, True.intro⟩, step286347⟩, True.intro⟩, True.intro⟩, step286348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123341 : Forces 13 101 11 [1,3,0,5,9,0,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step196958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196959⟩, True.intro⟩, True.intro⟩, step196960⟩, True.intro⟩, True.intro⟩, step196961⟩, step196962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67438 : Forces 13 101 10 [1,3,0,5,9,0,7,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123341
  decide +kernel

theorem step196963 : Forces 13 101 12 [1,3,0,5,0,9,7,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step196964 : Forces 13 101 12 [1,3,11,5,0,9,7,6,0,0,8,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step196965 : Forces 13 101 12 [1,3,0,5,11,9,7,6,0,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step286349 : Forces 13 101 13 [1,3,0,5,0,9,7,6,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286350 : Forces 13 101 13 [1,3,12,5,0,9,7,6,11,0,8,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step286351 : Forces 13 101 13 [1,3,0,5,12,9,7,6,11,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step286352 : Forces 13 101 13 [1,3,0,5,0,9,7,6,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step196966 : Forces 13 101 12 [1,3,0,5,0,9,7,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step286349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286350⟩, True.intro⟩, step286351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286353 : Forces 13 101 13 [1,3,0,5,0,9,7,6,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step286354 : Forces 13 101 13 [1,3,12,5,0,9,7,6,0,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286355 : Forces 13 101 13 [1,3,0,5,12,9,7,6,0,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step413109 : Forces 13 101 15 [1,3,0,5,0,9,7,6,12,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step413110 : Forces 13 101 15 [1,3,14,5,0,9,7,6,12,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step413111 : Forces 13 101 15 [1,3,0,5,14,9,7,6,12,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step366970 : Forces 13 101 14 [1,3,0,5,0,9,7,6,12,11,8,2] [] Required := by
  refine splitGap ?_ step413109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413110⟩, True.intro⟩, step413111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286356 : Forces 13 101 13 [1,3,0,5,0,9,7,6,12,11,8,2] [] Required := by
  refine advance 6 8 ?_ step366970
  decide +kernel

theorem step196967 : Forces 13 101 12 [1,3,0,5,0,9,7,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step286353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286354⟩, True.intro⟩, step286355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123342 : Forces 13 101 11 [1,3,0,5,0,9,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step196963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196964⟩, True.intro⟩, step196965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196966⟩, step196967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67439 : Forces 13 101 10 [1,3,0,5,0,9,7,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123342
  decide +kernel

theorem step196968 : Forces 13 101 12 [1,3,0,5,0,0,7,6,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step196969 : Forces 13 101 12 [1,3,11,5,0,0,7,6,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step286357 : Forces 13 101 13 [1,3,0,5,11,0,7,6,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286358 : Forces 13 101 13 [1,3,12,5,11,0,7,6,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step286359 : Forces 13 101 13 [1,3,0,5,11,12,7,6,9,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step286360 : Forces 13 101 13 [1,3,0,5,11,0,7,6,9,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step196970 : Forces 13 101 12 [1,3,0,5,11,0,7,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step286357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286358⟩, True.intro⟩, True.intro⟩, step286359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286361 : Forces 13 101 13 [1,3,0,5,0,11,7,6,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286362 : Forces 13 101 13 [1,3,12,5,0,11,7,6,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step413112 : Forces 13 101 15 [1,3,0,5,12,11,7,6,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413113 : Forces 13 101 15 [1,3,14,5,12,11,7,6,9,0,8,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step413114 : Forces 13 101 15 [1,3,0,5,12,11,7,6,9,14,8,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step366971 : Forces 13 101 14 [1,3,0,5,12,11,7,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step413112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286363 : Forces 13 101 13 [1,3,0,5,12,11,7,6,9,0,8,2] [] Required := by
  refine advance 6 8 ?_ step366971
  decide +kernel

theorem step286364 : Forces 13 101 13 [1,3,0,5,0,11,7,6,9,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step196971 : Forces 13 101 12 [1,3,0,5,0,11,7,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step286361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286362⟩, True.intro⟩, step286363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196972 : Forces 13 101 12 [1,3,0,5,0,0,7,6,9,11,8,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step123343 : Forces 13 101 11 [1,3,0,5,0,0,7,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step196968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196969⟩, True.intro⟩, step196970⟩, step196971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67440 : Forces 13 101 10 [1,3,0,5,0,0,7,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123343
  decide +kernel

theorem step196973 : Forces 13 101 12 [1,3,0,5,0,0,7,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step196974 : Forces 13 101 12 [1,3,11,5,0,0,7,6,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step286365 : Forces 13 101 13 [1,3,0,5,11,0,7,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step286366 : Forces 13 101 13 [1,3,12,5,11,0,7,6,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step286367 : Forces 13 101 13 [1,3,0,5,11,12,7,6,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step286368 : Forces 13 101 13 [1,3,0,5,11,0,7,6,12,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step196975 : Forces 13 101 12 [1,3,0,5,11,0,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step286365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286366⟩, True.intro⟩, True.intro⟩, step286367⟩, True.intro⟩, True.intro⟩, step286368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286369 : Forces 13 101 13 [1,3,0,5,0,11,7,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step286370 : Forces 13 101 13 [1,3,12,5,0,11,7,6,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step286371 : Forces 13 101 13 [1,3,0,5,12,11,7,6,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step286372 : Forces 13 101 13 [1,3,0,5,0,11,7,6,12,9,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step196976 : Forces 13 101 12 [1,3,0,5,0,11,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step286369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286370⟩, True.intro⟩, step286371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196977 : Forces 13 101 12 [1,3,0,5,0,0,7,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step123344 : Forces 13 101 11 [1,3,0,5,0,0,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step196973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196974⟩, True.intro⟩, step196975⟩, step196976⟩, True.intro⟩, True.intro⟩, step196977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67441 : Forces 13 101 10 [1,3,0,5,0,0,7,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step123344
  decide +kernel

theorem step31799 : Forces 13 101 9 [1,3,0,5,0,0,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step67436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67437⟩, True.intro⟩, step67438⟩, step67439⟩, True.intro⟩, True.intro⟩, step67440⟩, step67441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14359 : Forces 13 101 8 [1,3,0,5,0,0,7,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step31793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31794⟩, True.intro⟩, step31795⟩, step31796⟩, True.intro⟩, True.intro⟩, step31797⟩, step31798⟩, step31799⟩, True.intro⟩
  decide +kernel

theorem step31800 : Forces 13 101 9 [1,3,0,5,0,0,0,6,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262923148269a239482c518828c2),(1,p 0x65931492689e314824418820c2),(1,p 0x19314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step31801 : Forces 13 101 9 [1,3,8,5,0,0,0,6,7,0,0,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step31802 : Forces 13 101 9 [1,3,0,5,8,0,0,6,7,0,0,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step67442 : Forces 13 101 10 [1,3,0,5,0,8,0,6,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67443 : Forces 13 101 10 [1,3,9,5,0,8,0,6,7,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step67444 : Forces 13 101 10 [1,3,0,5,9,8,0,6,7,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step123345 : Forces 13 101 11 [1,3,0,5,0,8,9,6,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step123346 : Forces 13 101 11 [1,3,10,5,0,8,9,6,7,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step123347 : Forces 13 101 11 [1,3,0,5,10,8,9,6,7,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step123348 : Forces 13 101 11 [1,3,0,5,0,8,9,6,7,10,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step196978 : Forces 13 101 12 [1,3,0,5,0,8,9,6,7,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step196979 : Forces 13 101 12 [1,3,11,5,0,8,9,6,7,0,10,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step196980 : Forces 13 101 12 [1,3,0,5,11,8,9,6,7,0,10,2] [] Required := by
  refine priced 33 [(2,p 0xc98a48c520528e34618830c2),(1,p 0xc98a48c520528e2c518828c2),(3,p 0x5294)] ?_
  decide +kernel

theorem step196981 : Forces 13 101 12 [1,3,0,5,0,8,9,6,7,11,10,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step123349 : Forces 13 101 11 [1,3,0,5,0,8,9,6,7,0,10,2] [] Required := by
  refine splitGap ?_ step196978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196979⟩, True.intro⟩, step196980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67445 : Forces 13 101 10 [1,3,0,5,0,8,9,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step123345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123346⟩, True.intro⟩, step123347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123348⟩, step123349⟩, True.intro⟩
  decide +kernel

theorem step67446 : Forces 13 101 10 [1,3,0,5,0,8,0,6,7,9,0,2] [] Required := by
  refine priced 10000 [(114,p 0x3262d4316918b41524e622394834518828c2),(568,p 0x3262d4316918b41524e62239482c518828c2),(113,p 0x3262d4316918b41524e61e31482c518828c2),(455,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step123350 : Forces 13 101 11 [1,3,0,5,0,8,0,6,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123351 : Forces 13 101 11 [1,3,10,5,0,8,0,6,7,0,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step123352 : Forces 13 101 11 [1,3,0,5,10,8,0,6,7,0,9,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step286373 : Forces 13 101 13 [1,3,0,5,0,8,10,6,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286374 : Forces 13 101 13 [1,3,12,5,0,8,10,6,7,0,9,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step286375 : Forces 13 101 13 [1,3,0,5,12,8,10,6,7,0,9,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520528e34618830c2),(454,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step286376 : Forces 13 101 13 [1,3,0,5,0,8,10,6,7,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step196982 : Forces 13 101 12 [1,3,0,5,0,8,10,6,7,0,9,2] [] Required := by
  refine splitGap ?_ step286373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286374⟩, True.intro⟩, step286375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123353 : Forces 13 101 11 [1,3,0,5,0,8,10,6,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196982
  decide +kernel

theorem step123354 : Forces 13 101 11 [1,3,0,5,0,8,0,6,7,10,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step67447 : Forces 13 101 10 [1,3,0,5,0,8,0,6,7,0,9,2] [] Required := by
  refine splitGap ?_ step123350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123351⟩, True.intro⟩, step123352⟩, True.intro⟩, step123353⟩, True.intro⟩, True.intro⟩, step123354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31803 : Forces 13 101 9 [1,3,0,5,0,8,0,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step67442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67443⟩, True.intro⟩, step67444⟩, True.intro⟩, step67445⟩, True.intro⟩, True.intro⟩, step67446⟩, step67447⟩, True.intro⟩
  decide +kernel

theorem step67448 : Forces 13 101 10 [1,3,0,5,0,0,8,6,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step67449 : Forces 13 101 10 [1,3,9,5,0,0,8,6,7,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step67450 : Forces 13 101 10 [1,3,0,5,9,0,8,6,7,0,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step123355 : Forces 13 101 11 [1,3,0,5,0,9,8,6,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step123356 : Forces 13 101 11 [1,3,10,5,0,9,8,6,7,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step123357 : Forces 13 101 11 [1,3,0,5,10,9,8,6,7,0,0,2] [] Required := by
  refine priced 10000 [(294,p 0x32c98a48c520528e34518828c2),(588,p 0x1964c5245a902c518828c2),(589,p 0xcb252921c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step123358 : Forces 13 101 11 [1,3,0,5,0,9,8,6,7,10,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step196983 : Forces 13 101 12 [1,3,0,5,0,9,8,6,7,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step196984 : Forces 13 101 12 [1,3,11,5,0,9,8,6,7,0,10,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step196985 : Forces 13 101 12 [1,3,0,5,11,9,8,6,7,0,10,2] [] Required := by
  refine priced 33 [(2,p 0xc98a48c520528e34618830c2),(1,p 0xc98a48c520528e2c518828c2),(3,p 0x5294)] ?_
  decide +kernel

theorem step196986 : Forces 13 101 12 [1,3,0,5,0,9,8,6,7,11,10,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step123359 : Forces 13 101 11 [1,3,0,5,0,9,8,6,7,0,10,2] [] Required := by
  refine splitGap ?_ step196983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196984⟩, True.intro⟩, step196985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67451 : Forces 13 101 10 [1,3,0,5,0,9,8,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step123355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123356⟩, True.intro⟩, step123357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123358⟩, step123359⟩, True.intro⟩
  decide +kernel

theorem step67452 : Forces 13 101 10 [1,3,0,5,0,0,8,6,7,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step123360 : Forces 13 101 11 [1,3,0,5,0,0,8,6,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step123361 : Forces 13 101 11 [1,3,10,5,0,0,8,6,7,0,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step123362 : Forces 13 101 11 [1,3,0,5,10,0,8,6,7,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step286377 : Forces 13 101 13 [1,3,0,5,0,10,8,6,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286378 : Forces 13 101 13 [1,3,12,5,0,10,8,6,7,0,9,2] [] Required := by
  refine collision 0 4 6 9 21 ?_
  decide +kernel

theorem step286379 : Forces 13 101 13 [1,3,0,5,12,10,8,6,7,0,9,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c5a8c3c618830c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step286380 : Forces 13 101 13 [1,3,0,5,0,10,8,6,7,12,9,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step196987 : Forces 13 101 12 [1,3,0,5,0,10,8,6,7,0,9,2] [] Required := by
  refine splitGap ?_ step286377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286378⟩, True.intro⟩, step286379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123363 : Forces 13 101 11 [1,3,0,5,0,10,8,6,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196987
  decide +kernel

theorem step123364 : Forces 13 101 11 [1,3,0,5,0,0,8,6,7,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step67453 : Forces 13 101 10 [1,3,0,5,0,0,8,6,7,0,9,2] [] Required := by
  refine splitGap ?_ step123360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123361⟩, True.intro⟩, step123362⟩, step123363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31804 : Forces 13 101 9 [1,3,0,5,0,0,8,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step67448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67449⟩, True.intro⟩, step67450⟩, step67451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67452⟩, step67453⟩, True.intro⟩
  decide +kernel

theorem step31805 : Forces 13 101 9 [1,3,0,5,0,0,0,6,7,8,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step67454 : Forces 13 101 10 [1,3,0,5,0,0,0,6,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step67455 : Forces 13 101 10 [1,3,9,5,0,0,0,6,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step196988 : Forces 13 101 12 [1,3,0,5,9,0,0,6,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step196989 : Forces 13 101 12 [1,3,11,5,9,0,0,6,7,0,8,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step286381 : Forces 13 101 13 [1,3,0,5,9,11,0,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step286382 : Forces 13 101 13 [1,3,12,5,9,11,0,6,7,0,8,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step286383 : Forces 13 101 13 [1,3,0,5,9,11,12,6,7,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step286384 : Forces 13 101 13 [1,3,0,5,9,11,0,6,7,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step196990 : Forces 13 101 12 [1,3,0,5,9,11,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step286381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286383⟩, True.intro⟩, True.intro⟩, step286384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286385 : Forces 13 101 13 [1,3,0,5,9,0,11,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286386 : Forces 13 101 13 [1,3,12,5,9,0,11,6,7,0,8,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step286387 : Forces 13 101 13 [1,3,0,5,9,12,11,6,7,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step286388 : Forces 13 101 13 [1,3,0,5,9,0,11,6,7,12,8,2] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step196991 : Forces 13 101 12 [1,3,0,5,9,0,11,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step286385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286386⟩, True.intro⟩, True.intro⟩, step286387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196992 : Forces 13 101 12 [1,3,0,5,9,0,0,6,7,11,8,2] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step123365 : Forces 13 101 11 [1,3,0,5,9,0,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step196988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196989⟩, True.intro⟩, True.intro⟩, step196990⟩, step196991⟩, True.intro⟩, True.intro⟩, step196992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67456 : Forces 13 101 10 [1,3,0,5,9,0,0,6,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123365
  decide +kernel

theorem step196993 : Forces 13 101 12 [1,3,0,5,0,9,0,6,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196994 : Forces 13 101 12 [1,3,11,5,0,9,0,6,7,0,8,2] [] Required := by
  refine priced 10002 [(1429,p 0x325a9229482641cc3462902946),(1428,p 0x529420e7162948)] ?_
  decide +kernel

theorem step286389 : Forces 13 101 13 [1,3,0,5,11,9,0,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step286390 : Forces 13 101 13 [1,3,12,5,11,9,0,6,7,0,8,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step286391 : Forces 13 101 13 [1,3,0,5,11,9,12,6,7,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step286392 : Forces 13 101 13 [1,3,0,5,11,9,0,6,7,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step196995 : Forces 13 101 12 [1,3,0,5,11,9,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step286389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286391⟩, True.intro⟩, True.intro⟩, step286392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286393 : Forces 13 101 13 [1,3,0,5,0,9,11,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286394 : Forces 13 101 13 [1,3,12,5,0,9,11,6,7,0,8,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step286395 : Forces 13 101 13 [1,3,0,5,12,9,11,6,7,0,8,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step286396 : Forces 13 101 13 [1,3,0,5,0,9,11,6,7,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step196996 : Forces 13 101 12 [1,3,0,5,0,9,11,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step286393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286394⟩, True.intro⟩, step286395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286397 : Forces 13 101 13 [1,3,0,5,0,9,0,6,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step286398 : Forces 13 101 13 [1,3,12,5,0,9,0,6,7,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286399 : Forces 13 101 13 [1,3,0,5,12,9,0,6,7,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step286400 : Forces 13 101 13 [1,3,0,5,0,9,12,6,7,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step196997 : Forces 13 101 12 [1,3,0,5,0,9,0,6,7,11,8,2] [] Required := by
  refine splitGap ?_ step286397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286398⟩, True.intro⟩, step286399⟩, True.intro⟩, step286400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123366 : Forces 13 101 11 [1,3,0,5,0,9,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step196993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196994⟩, True.intro⟩, step196995⟩, True.intro⟩, step196996⟩, True.intro⟩, True.intro⟩, step196997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67457 : Forces 13 101 10 [1,3,0,5,0,9,0,6,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123366
  decide +kernel

theorem step196998 : Forces 13 101 12 [1,3,0,5,0,0,9,6,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step196999 : Forces 13 101 12 [1,3,11,5,0,0,9,6,7,0,8,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step286401 : Forces 13 101 13 [1,3,0,5,11,0,9,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286402 : Forces 13 101 13 [1,3,12,5,11,0,9,6,7,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step286403 : Forces 13 101 13 [1,3,0,5,11,12,9,6,7,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step286404 : Forces 13 101 13 [1,3,0,5,11,0,9,6,7,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step197000 : Forces 13 101 12 [1,3,0,5,11,0,9,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step286401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286402⟩, True.intro⟩, True.intro⟩, step286403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286405 : Forces 13 101 13 [1,3,0,5,0,11,9,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286406 : Forces 13 101 13 [1,3,12,5,0,11,9,6,7,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step413115 : Forces 13 101 15 [1,3,0,5,12,11,9,6,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413116 : Forces 13 101 15 [1,3,14,5,12,11,9,6,7,0,8,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step413117 : Forces 13 101 15 [1,3,0,5,12,11,9,6,7,14,8,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step366972 : Forces 13 101 14 [1,3,0,5,12,11,9,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step413115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286407 : Forces 13 101 13 [1,3,0,5,12,11,9,6,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step366972
  decide +kernel

theorem step286408 : Forces 13 101 13 [1,3,0,5,0,11,9,6,7,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step197001 : Forces 13 101 12 [1,3,0,5,0,11,9,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step286405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286406⟩, True.intro⟩, step286407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197002 : Forces 13 101 12 [1,3,0,5,0,0,9,6,7,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step123367 : Forces 13 101 11 [1,3,0,5,0,0,9,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step196998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196999⟩, True.intro⟩, step197000⟩, step197001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67458 : Forces 13 101 10 [1,3,0,5,0,0,9,6,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123367
  decide +kernel

theorem step67459 : Forces 13 101 10 [1,3,0,5,0,0,0,6,7,9,8,2] [] Required := by
  refine priced 10000 [(667,p 0x269a239482c518828c2),(666,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step31806 : Forces 13 101 9 [1,3,0,5,0,0,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step67454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67455⟩, True.intro⟩, step67456⟩, step67457⟩, step67458⟩, True.intro⟩, True.intro⟩, step67459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14360 : Forces 13 101 8 [1,3,0,5,0,0,0,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step31800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31801⟩, True.intro⟩, step31802⟩, step31803⟩, step31804⟩, True.intro⟩, True.intro⟩, step31805⟩, step31806⟩, True.intro⟩
  decide +kernel

end Pure13L101
