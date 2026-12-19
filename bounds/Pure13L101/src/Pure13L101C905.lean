import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32811 : Forces 13 101 9 [1,3,0,6,0,0,7,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step32812 : Forces 13 101 9 [1,3,8,6,0,0,7,5,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step70321 : Forces 13 101 10 [1,3,0,6,8,0,7,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831439882c518828c2),(1,p 0x6596494a04a4e447314318824418820c2),(1,p 0x1965325281e318a1c318818c2)] ?_
  decide +kernel

theorem step70322 : Forces 13 101 10 [1,3,9,6,8,0,7,5,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step70323 : Forces 13 101 10 [1,3,0,6,8,9,7,5,0,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x32cb2625031271493094944a4844818840c2),(555,p 0xcb2c98940949c4a4c2c518828c2),(1389,p 0x325294)] ?_
  decide +kernel

theorem step70324 : Forces 13 101 10 [1,3,0,6,8,0,7,5,9,0,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step127923 : Forces 13 101 11 [1,3,0,6,8,0,7,5,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127924 : Forces 13 101 11 [1,3,10,6,8,0,7,5,0,9,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step127925 : Forces 13 101 11 [1,3,0,6,8,10,7,5,0,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step127926 : Forces 13 101 11 [1,3,0,6,8,0,7,5,10,9,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step127927 : Forces 13 101 11 [1,3,0,6,8,0,7,5,0,9,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70325 : Forces 13 101 10 [1,3,0,6,8,0,7,5,0,9,0,2] [] Required := by
  refine splitGap ?_ step127923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127924⟩, True.intro⟩, True.intro⟩, step127925⟩, True.intro⟩, True.intro⟩, step127926⟩, True.intro⟩, step127927⟩, True.intro⟩
  decide +kernel

theorem step127928 : Forces 13 101 11 [1,3,0,6,8,0,7,5,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127929 : Forces 13 101 11 [1,3,10,6,8,0,7,5,0,0,9,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step127930 : Forces 13 101 11 [1,3,0,6,8,10,7,5,0,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0x65931281493894984a4a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step127931 : Forces 13 101 11 [1,3,0,6,8,0,7,5,10,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step371439 : Forces 13 101 14 [1,3,0,6,8,0,7,5,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371440 : Forces 13 101 14 [1,3,13,6,8,0,7,5,0,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step371441 : Forces 13 101 14 [1,3,0,6,8,13,7,5,0,10,9,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step371442 : Forces 13 101 14 [1,3,0,6,8,0,7,5,13,10,9,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step292926 : Forces 13 101 13 [1,3,0,6,8,0,7,5,0,10,9,2] [] Required := by
  refine splitGap ?_ step371439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371440⟩, True.intro⟩, True.intro⟩, step371441⟩, True.intro⟩, True.intro⟩, step371442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202390 : Forces 13 101 12 [1,3,0,6,8,0,7,5,0,10,9,2] [] Required := by
  refine advance 6 8 ?_ step292926
  decide +kernel

theorem step127932 : Forces 13 101 11 [1,3,0,6,8,0,7,5,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step202390
  decide +kernel

theorem step70326 : Forces 13 101 10 [1,3,0,6,8,0,7,5,0,0,9,2] [] Required := by
  refine splitGap ?_ step127928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127929⟩, True.intro⟩, True.intro⟩, step127930⟩, True.intro⟩, True.intro⟩, step127931⟩, step127932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32813 : Forces 13 101 9 [1,3,0,6,8,0,7,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step70321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70322⟩, True.intro⟩, True.intro⟩, step70323⟩, True.intro⟩, True.intro⟩, step70324⟩, step70325⟩, step70326⟩, True.intro⟩
  decide +kernel

theorem step70327 : Forces 13 101 10 [1,3,0,6,0,8,7,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step70328 : Forces 13 101 10 [1,3,9,6,0,8,7,5,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step70329 : Forces 13 101 10 [1,3,0,6,9,8,7,5,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step70330 : Forces 13 101 10 [1,3,0,6,0,8,7,5,9,0,0,2] [] Required := by
  refine priced 10000 [(69,p 0x32c98a48c520628e29462649483c618830c2),(276,p 0x32c98a48c520628e29462641482c518828c2),(1103,p 0xcb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step127933 : Forces 13 101 11 [1,3,0,6,0,8,7,5,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127934 : Forces 13 101 11 [1,3,10,6,0,8,7,5,0,9,0,2] [] Required := by
  refine collision 0 4 5 8 20 ?_
  decide +kernel

theorem step127935 : Forces 13 101 11 [1,3,0,6,10,8,7,5,0,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step127936 : Forces 13 101 11 [1,3,0,6,0,8,7,5,10,9,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step127937 : Forces 13 101 11 [1,3,0,6,0,8,7,5,0,9,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70331 : Forces 13 101 10 [1,3,0,6,0,8,7,5,0,9,0,2] [] Required := by
  refine splitGap ?_ step127933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127934⟩, True.intro⟩, step127935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127936⟩, True.intro⟩, step127937⟩, True.intro⟩
  decide +kernel

theorem step127938 : Forces 13 101 11 [1,3,0,6,0,8,7,5,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step127939 : Forces 13 101 11 [1,3,10,6,0,8,7,5,0,0,9,2] [] Required := by
  refine collision 0 4 5 8 20 ?_
  decide +kernel

theorem step127940 : Forces 13 101 11 [1,3,0,6,10,8,7,5,0,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0x65931281493894984a4a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step127941 : Forces 13 101 11 [1,3,0,6,0,8,7,5,10,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step371443 : Forces 13 101 14 [1,3,0,6,0,8,7,5,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step371444 : Forces 13 101 14 [1,3,13,6,0,8,7,5,0,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step371445 : Forces 13 101 14 [1,3,0,6,13,8,7,5,0,10,9,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step415308 : Forces 13 101 15 [1,3,0,6,0,8,7,5,13,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step415309 : Forces 13 101 15 [1,3,14,6,0,8,7,5,13,10,9,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step415310 : Forces 13 101 15 [1,3,0,6,14,8,7,5,13,10,9,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step371446 : Forces 13 101 14 [1,3,0,6,0,8,7,5,13,10,9,2] [] Required := by
  refine splitGap ?_ step415308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415309⟩, True.intro⟩, step415310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292927 : Forces 13 101 13 [1,3,0,6,0,8,7,5,0,10,9,2] [] Required := by
  refine splitGap ?_ step371443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371444⟩, True.intro⟩, step371445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202391 : Forces 13 101 12 [1,3,0,6,0,8,7,5,0,10,9,2] [] Required := by
  refine advance 6 8 ?_ step292927
  decide +kernel

theorem step127942 : Forces 13 101 11 [1,3,0,6,0,8,7,5,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step202391
  decide +kernel

theorem step70332 : Forces 13 101 10 [1,3,0,6,0,8,7,5,0,0,9,2] [] Required := by
  refine splitGap ?_ step127938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127939⟩, True.intro⟩, step127940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127941⟩, step127942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32814 : Forces 13 101 9 [1,3,0,6,0,8,7,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step70327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70328⟩, True.intro⟩, step70329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70330⟩, step70331⟩, step70332⟩, True.intro⟩
  decide +kernel

theorem step70333 : Forces 13 101 10 [1,3,0,6,0,0,7,5,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step70334 : Forces 13 101 10 [1,3,9,6,0,0,7,5,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step70335 : Forces 13 101 10 [1,3,0,6,9,0,7,5,8,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step70336 : Forces 13 101 10 [1,3,0,6,0,9,7,5,8,0,0,2] [] Required := by
  refine priced 10000 [(69,p 0x32c98a48c520628e29462649483c618830c2),(276,p 0x32c98a48c520628e29462641482c518828c2),(1103,p 0xcb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step70337 : Forces 13 101 10 [1,3,0,6,0,0,7,5,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step127943 : Forces 13 101 11 [1,3,0,6,0,0,7,5,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step127944 : Forces 13 101 11 [1,3,10,6,0,0,7,5,8,0,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step127945 : Forces 13 101 11 [1,3,0,6,10,0,7,5,8,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step415311 : Forces 13 101 15 [1,3,0,6,0,10,7,5,8,0,9,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step415312 : Forces 13 101 15 [1,3,14,6,0,10,7,5,8,0,9,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step415313 : Forces 13 101 15 [1,3,0,6,14,10,7,5,8,0,9,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step415314 : Forces 13 101 15 [1,3,0,6,0,10,7,5,8,14,9,2] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step371447 : Forces 13 101 14 [1,3,0,6,0,10,7,5,8,0,9,2] [] Required := by
  refine splitGap ?_ step415311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415312⟩, True.intro⟩, step415313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292928 : Forces 13 101 13 [1,3,0,6,0,10,7,5,8,0,9,2] [] Required := by
  refine advance 7 9 ?_ step371447
  decide +kernel

theorem step202392 : Forces 13 101 12 [1,3,0,6,0,10,7,5,8,0,9,2] [] Required := by
  refine advance 6 8 ?_ step292928
  decide +kernel

theorem step127946 : Forces 13 101 11 [1,3,0,6,0,10,7,5,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step202392
  decide +kernel

theorem step127947 : Forces 13 101 11 [1,3,0,6,0,0,7,5,8,10,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step70338 : Forces 13 101 10 [1,3,0,6,0,0,7,5,8,0,9,2] [] Required := by
  refine splitGap ?_ step127943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127944⟩, True.intro⟩, step127945⟩, step127946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32815 : Forces 13 101 9 [1,3,0,6,0,0,7,5,8,0,0,2] [] Required := by
  refine splitGap ?_ step70333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70334⟩, True.intro⟩, step70335⟩, step70336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70337⟩, step70338⟩, True.intro⟩
  decide +kernel

theorem step70339 : Forces 13 101 10 [1,3,0,6,0,0,7,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step70340 : Forces 13 101 10 [1,3,9,6,0,0,7,5,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step127948 : Forces 13 101 11 [1,3,0,6,9,0,7,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127949 : Forces 13 101 11 [1,3,10,6,9,0,7,5,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step127950 : Forces 13 101 11 [1,3,0,6,9,10,7,5,0,8,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c98940a49c4a4c34518828c2),(527,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step127951 : Forces 13 101 11 [1,3,0,6,9,0,7,5,10,8,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step127952 : Forces 13 101 11 [1,3,0,6,9,0,7,5,0,8,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70341 : Forces 13 101 10 [1,3,0,6,9,0,7,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step127948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127949⟩, True.intro⟩, True.intro⟩, step127950⟩, True.intro⟩, True.intro⟩, step127951⟩, True.intro⟩, step127952⟩, True.intro⟩
  decide +kernel

theorem step127953 : Forces 13 101 11 [1,3,0,6,0,9,7,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127954 : Forces 13 101 11 [1,3,10,6,0,9,7,5,0,8,0,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step127955 : Forces 13 101 11 [1,3,0,6,10,9,7,5,0,8,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step127956 : Forces 13 101 11 [1,3,0,6,0,9,7,5,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step127957 : Forces 13 101 11 [1,3,0,6,0,9,7,5,0,8,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70342 : Forces 13 101 10 [1,3,0,6,0,9,7,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step127953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127954⟩, True.intro⟩, step127955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127956⟩, True.intro⟩, step127957⟩, True.intro⟩
  decide +kernel

theorem step70343 : Forces 13 101 10 [1,3,0,6,0,0,7,5,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step127958 : Forces 13 101 11 [1,3,0,6,0,0,7,5,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step127959 : Forces 13 101 11 [1,3,10,6,0,0,7,5,0,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step371448 : Forces 13 101 14 [1,3,0,6,10,0,7,5,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371449 : Forces 13 101 14 [1,3,13,6,10,0,7,5,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step415315 : Forces 13 101 15 [1,3,0,6,10,13,7,5,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415316 : Forces 13 101 15 [1,3,14,6,10,13,7,5,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step415317 : Forces 13 101 15 [1,3,0,6,10,13,7,5,14,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step371450 : Forces 13 101 14 [1,3,0,6,10,13,7,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step415315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371451 : Forces 13 101 14 [1,3,0,6,10,0,7,5,13,8,9,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step292929 : Forces 13 101 13 [1,3,0,6,10,0,7,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step371448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371449⟩, True.intro⟩, True.intro⟩, step371450⟩, True.intro⟩, True.intro⟩, step371451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202393 : Forces 13 101 12 [1,3,0,6,10,0,7,5,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step292929
  decide +kernel

theorem step127960 : Forces 13 101 11 [1,3,0,6,10,0,7,5,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step202393
  decide +kernel

theorem step127961 : Forces 13 101 11 [1,3,0,6,0,10,7,5,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step127962 : Forces 13 101 11 [1,3,0,6,0,0,7,5,10,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step70344 : Forces 13 101 10 [1,3,0,6,0,0,7,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step127958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127959⟩, True.intro⟩, step127960⟩, step127961⟩, True.intro⟩, True.intro⟩, step127962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32816 : Forces 13 101 9 [1,3,0,6,0,0,7,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step70339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70340⟩, True.intro⟩, step70341⟩, step70342⟩, True.intro⟩, True.intro⟩, step70343⟩, True.intro⟩, step70344⟩, True.intro⟩
  decide +kernel

theorem step70345 : Forces 13 101 10 [1,3,0,6,0,0,7,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step70346 : Forces 13 101 10 [1,3,9,6,0,0,7,5,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step202394 : Forces 13 101 12 [1,3,0,6,9,0,7,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step202395 : Forces 13 101 12 [1,3,11,6,9,0,7,5,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step371452 : Forces 13 101 14 [1,3,0,6,9,11,7,5,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step371453 : Forces 13 101 14 [1,3,13,6,9,11,7,5,0,0,8,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step371454 : Forces 13 101 14 [1,3,0,6,9,11,7,5,13,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step371455 : Forces 13 101 14 [1,3,0,6,9,11,7,5,0,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step292930 : Forces 13 101 13 [1,3,0,6,9,11,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step371452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371454⟩, step371455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202396 : Forces 13 101 12 [1,3,0,6,9,11,7,5,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step292930
  decide +kernel

theorem step371456 : Forces 13 101 14 [1,3,0,6,9,0,7,5,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step371457 : Forces 13 101 14 [1,3,13,6,9,0,7,5,11,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step371458 : Forces 13 101 14 [1,3,0,6,9,13,7,5,11,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step371459 : Forces 13 101 14 [1,3,0,6,9,0,7,5,11,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step292931 : Forces 13 101 13 [1,3,0,6,9,0,7,5,11,0,8,2] [] Required := by
  refine splitGap ?_ step371456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371457⟩, True.intro⟩, True.intro⟩, step371458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202397 : Forces 13 101 12 [1,3,0,6,9,0,7,5,11,0,8,2] [] Required := by
  refine advance 6 8 ?_ step292931
  decide +kernel

theorem step371460 : Forces 13 101 14 [1,3,0,6,9,0,7,5,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371461 : Forces 13 101 14 [1,3,13,6,9,0,7,5,0,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step415318 : Forces 13 101 15 [1,3,0,6,9,13,7,5,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415319 : Forces 13 101 15 [1,3,14,6,9,13,7,5,0,11,8,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step415320 : Forces 13 101 15 [1,3,0,6,9,13,7,5,14,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step371462 : Forces 13 101 14 [1,3,0,6,9,13,7,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step415318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415321 : Forces 13 101 15 [1,3,0,6,9,0,7,5,13,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step415322 : Forces 13 101 15 [1,3,14,6,9,0,7,5,13,11,8,2] [] Required := by
  refine collision 1 5 8 11 32 ?_
  decide +kernel

theorem step415323 : Forces 13 101 15 [1,3,0,6,9,14,7,5,13,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step371463 : Forces 13 101 14 [1,3,0,6,9,0,7,5,13,11,8,2] [] Required := by
  refine splitGap ?_ step415321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415322⟩, True.intro⟩, True.intro⟩, step415323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292932 : Forces 13 101 13 [1,3,0,6,9,0,7,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step371460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371461⟩, True.intro⟩, True.intro⟩, step371462⟩, True.intro⟩, True.intro⟩, step371463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202398 : Forces 13 101 12 [1,3,0,6,9,0,7,5,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step292932
  decide +kernel

theorem step127963 : Forces 13 101 11 [1,3,0,6,9,0,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step202394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202395⟩, True.intro⟩, True.intro⟩, step202396⟩, True.intro⟩, True.intro⟩, step202397⟩, step202398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70347 : Forces 13 101 10 [1,3,0,6,9,0,7,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127963
  decide +kernel

theorem step202399 : Forces 13 101 12 [1,3,0,6,0,9,7,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step202400 : Forces 13 101 12 [1,3,11,6,0,9,7,5,0,0,8,2] [] Required := by
  refine collision 0 4 5 8 21 ?_
  decide +kernel

theorem step371464 : Forces 13 101 14 [1,3,0,6,11,9,7,5,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step371465 : Forces 13 101 14 [1,3,13,6,11,9,7,5,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step415324 : Forces 13 101 15 [1,3,0,6,11,9,7,5,13,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415325 : Forces 13 101 15 [1,3,14,6,11,9,7,5,13,0,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step415326 : Forces 13 101 15 [1,3,0,6,11,9,7,5,13,14,8,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step371466 : Forces 13 101 14 [1,3,0,6,11,9,7,5,13,0,8,2] [] Required := by
  refine splitGap ?_ step415324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371467 : Forces 13 101 14 [1,3,0,6,11,9,7,5,0,13,8,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step292933 : Forces 13 101 13 [1,3,0,6,11,9,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step371464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371466⟩, step371467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202401 : Forces 13 101 12 [1,3,0,6,11,9,7,5,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step292933
  decide +kernel

theorem step202402 : Forces 13 101 12 [1,3,0,6,0,9,7,5,11,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step202403 : Forces 13 101 12 [1,3,0,6,0,9,7,5,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step127964 : Forces 13 101 11 [1,3,0,6,0,9,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step202399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202400⟩, True.intro⟩, step202401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202402⟩, step202403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70348 : Forces 13 101 10 [1,3,0,6,0,9,7,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127964
  decide +kernel

theorem step202404 : Forces 13 101 12 [1,3,0,6,0,0,7,5,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step202405 : Forces 13 101 12 [1,3,11,6,0,0,7,5,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step371468 : Forces 13 101 14 [1,3,0,6,11,0,7,5,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step371469 : Forces 13 101 14 [1,3,13,6,11,0,7,5,9,0,8,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step436888 : Forces 13 101 16 [1,3,0,6,11,13,7,5,9,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436889 : Forces 13 101 16 [1,3,15,6,11,13,7,5,9,0,8,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step436890 : Forces 13 101 16 [1,3,0,6,11,13,7,5,9,15,8,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step415327 : Forces 13 101 15 [1,3,0,6,11,13,7,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step436888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371470 : Forces 13 101 14 [1,3,0,6,11,13,7,5,9,0,8,2] [] Required := by
  refine advance 7 9 ?_ step415327
  decide +kernel

theorem step371471 : Forces 13 101 14 [1,3,0,6,11,0,7,5,9,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step292934 : Forces 13 101 13 [1,3,0,6,11,0,7,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step371468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371469⟩, True.intro⟩, True.intro⟩, step371470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202406 : Forces 13 101 12 [1,3,0,6,11,0,7,5,9,0,8,2] [] Required := by
  refine advance 6 8 ?_ step292934
  decide +kernel

theorem step371472 : Forces 13 101 14 [1,3,0,6,0,11,7,5,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371473 : Forces 13 101 14 [1,3,13,6,0,11,7,5,9,0,8,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step436891 : Forces 13 101 16 [1,3,0,6,13,11,7,5,9,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436892 : Forces 13 101 16 [1,3,15,6,13,11,7,5,9,0,8,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step436893 : Forces 13 101 16 [1,3,0,6,13,11,7,5,9,15,8,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step415328 : Forces 13 101 15 [1,3,0,6,13,11,7,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step436891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371474 : Forces 13 101 14 [1,3,0,6,13,11,7,5,9,0,8,2] [] Required := by
  refine advance 7 9 ?_ step415328
  decide +kernel

theorem step371475 : Forces 13 101 14 [1,3,0,6,0,11,7,5,9,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step292935 : Forces 13 101 13 [1,3,0,6,0,11,7,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step371472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371473⟩, True.intro⟩, step371474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202407 : Forces 13 101 12 [1,3,0,6,0,11,7,5,9,0,8,2] [] Required := by
  refine advance 6 8 ?_ step292935
  decide +kernel

theorem step202408 : Forces 13 101 12 [1,3,0,6,0,0,7,5,9,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step127965 : Forces 13 101 11 [1,3,0,6,0,0,7,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step202404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202405⟩, True.intro⟩, step202406⟩, step202407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70349 : Forces 13 101 10 [1,3,0,6,0,0,7,5,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127965
  decide +kernel

theorem step202409 : Forces 13 101 12 [1,3,0,6,0,0,7,5,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step202410 : Forces 13 101 12 [1,3,11,6,0,0,7,5,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step202411 : Forces 13 101 12 [1,3,0,6,11,0,7,5,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step371476 : Forces 13 101 14 [1,3,0,6,0,11,7,5,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step371477 : Forces 13 101 14 [1,3,13,6,0,11,7,5,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step371478 : Forces 13 101 14 [1,3,0,6,13,11,7,5,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step371479 : Forces 13 101 14 [1,3,0,6,0,11,7,5,13,9,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step292936 : Forces 13 101 13 [1,3,0,6,0,11,7,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step371476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371477⟩, True.intro⟩, step371478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202412 : Forces 13 101 12 [1,3,0,6,0,11,7,5,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step292936
  decide +kernel

theorem step202413 : Forces 13 101 12 [1,3,0,6,0,0,7,5,11,9,8,2] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step127966 : Forces 13 101 11 [1,3,0,6,0,0,7,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step202409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202410⟩, True.intro⟩, step202411⟩, step202412⟩, True.intro⟩, True.intro⟩, step202413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70350 : Forces 13 101 10 [1,3,0,6,0,0,7,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step127966
  decide +kernel

theorem step32817 : Forces 13 101 9 [1,3,0,6,0,0,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step70345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70346⟩, True.intro⟩, step70347⟩, step70348⟩, True.intro⟩, True.intro⟩, step70349⟩, step70350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14583 : Forces 13 101 8 [1,3,0,6,0,0,7,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step32811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32812⟩, True.intro⟩, step32813⟩, step32814⟩, True.intro⟩, True.intro⟩, step32815⟩, step32816⟩, step32817⟩, True.intro⟩
  decide +kernel

end Pure13L101
