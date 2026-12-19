import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32630 : Forces 13 101 9 [1,3,0,7,0,0,5,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step32631 : Forces 13 101 9 [1,3,8,7,0,0,5,6,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step69824 : Forces 13 101 10 [1,3,0,7,8,0,5,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831439882c518828c2),(1,p 0x6596494a04a4e447314318824418820c2),(1,p 0x1965325281e318a1c318818c2)] ?_
  decide +kernel

theorem step69825 : Forces 13 101 10 [1,3,9,7,8,0,5,6,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c83143988),(1,p 0x6596494a04a4e4473143188),(1,p 0x1965325281e318a)] ?_
  decide +kernel

theorem step69826 : Forces 13 101 10 [1,3,0,7,8,9,5,6,0,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x32cb2625031271493094944a4844818840c2),(555,p 0xcb2c98940949c4a4c2c518828c2),(1389,p 0x325294)] ?_
  decide +kernel

theorem step69827 : Forces 13 101 10 [1,3,0,7,8,0,5,6,9,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step127086 : Forces 13 101 11 [1,3,0,7,8,0,5,6,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127087 : Forces 13 101 11 [1,3,10,7,8,0,5,6,0,9,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step127088 : Forces 13 101 11 [1,3,0,7,8,10,5,6,0,9,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step127089 : Forces 13 101 11 [1,3,0,7,8,0,5,6,10,9,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step370587 : Forces 13 101 14 [1,3,0,7,8,0,5,6,0,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370588 : Forces 13 101 14 [1,3,13,7,8,0,5,6,0,9,10,2] [] Required := by
  refine priced 5001 [(469,p 0x64b4a0524e4483143988),(156,p 0x54a4a04a4e4483143988)] ?_
  decide +kernel

theorem step370589 : Forces 13 101 14 [1,3,0,7,8,13,5,6,0,9,10,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step370590 : Forces 13 101 14 [1,3,0,7,8,0,5,6,13,9,10,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step291751 : Forces 13 101 13 [1,3,0,7,8,0,5,6,0,9,10,2] [] Required := by
  refine splitGap ?_ step370587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370588⟩, True.intro⟩, True.intro⟩, step370589⟩, True.intro⟩, True.intro⟩, step370590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201301 : Forces 13 101 12 [1,3,0,7,8,0,5,6,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step291751
  decide +kernel

theorem step127090 : Forces 13 101 11 [1,3,0,7,8,0,5,6,0,9,10,2] [] Required := by
  refine advance 6 8 ?_ step201301
  decide +kernel

theorem step69828 : Forces 13 101 10 [1,3,0,7,8,0,5,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step127086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127087⟩, True.intro⟩, True.intro⟩, step127088⟩, True.intro⟩, True.intro⟩, step127089⟩, True.intro⟩, step127090⟩, True.intro⟩
  decide +kernel

theorem step69829 : Forces 13 101 10 [1,3,0,7,8,0,5,6,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32632 : Forces 13 101 9 [1,3,0,7,8,0,5,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step69824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69825⟩, True.intro⟩, True.intro⟩, step69826⟩, True.intro⟩, True.intro⟩, step69827⟩, step69828⟩, step69829⟩, True.intro⟩
  decide +kernel

theorem step69830 : Forces 13 101 10 [1,3,0,7,0,8,5,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step69831 : Forces 13 101 10 [1,3,9,7,0,8,5,6,0,0,0,2] [] Required := by
  refine collision 1 4 5 8 19 ?_
  decide +kernel

theorem step69832 : Forces 13 101 10 [1,3,0,7,9,8,5,6,0,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x32cb2625031271493094944a4844818840c2),(555,p 0xcb2c98940949c4a4c2c518828c2),(1389,p 0x325294)] ?_
  decide +kernel

theorem step69833 : Forces 13 101 10 [1,3,0,7,0,8,5,6,9,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x1964c524529029472239482c418820c2),(1,p 0xcb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step127091 : Forces 13 101 11 [1,3,0,7,0,8,5,6,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127092 : Forces 13 101 11 [1,3,10,7,0,8,5,6,0,9,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step127093 : Forces 13 101 11 [1,3,0,7,10,8,5,6,0,9,0,2] [] Required := by
  refine priced 33 [(1,p 0x19316a326250312714930a4944a483c718838c2),(2,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step127094 : Forces 13 101 11 [1,3,0,7,0,8,5,6,10,9,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step127095 : Forces 13 101 11 [1,3,0,7,0,8,5,6,0,9,10,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step69834 : Forces 13 101 10 [1,3,0,7,0,8,5,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step127091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127092⟩, True.intro⟩, step127093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127094⟩, True.intro⟩, step127095⟩, True.intro⟩
  decide +kernel

theorem step69835 : Forces 13 101 10 [1,3,0,7,0,8,5,6,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32633 : Forces 13 101 9 [1,3,0,7,0,8,5,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step69830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69831⟩, True.intro⟩, step69832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69833⟩, step69834⟩, step69835⟩, True.intro⟩
  decide +kernel

theorem step69836 : Forces 13 101 10 [1,3,0,7,0,0,5,6,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step69837 : Forces 13 101 10 [1,3,9,7,0,0,5,6,8,0,0,2] [] Required := by
  refine collision 1 4 6 9 19 ?_
  decide +kernel

theorem step69838 : Forces 13 101 10 [1,3,0,7,9,0,5,6,8,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step69839 : Forces 13 101 10 [1,3,0,7,0,9,5,6,8,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step69840 : Forces 13 101 10 [1,3,0,7,0,0,5,6,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step69841 : Forces 13 101 10 [1,3,0,7,0,0,5,6,8,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32634 : Forces 13 101 9 [1,3,0,7,0,0,5,6,8,0,0,2] [] Required := by
  refine splitGap ?_ step69836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69837⟩, True.intro⟩, step69838⟩, step69839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69840⟩, step69841⟩, True.intro⟩
  decide +kernel

theorem step69842 : Forces 13 101 10 [1,3,0,7,0,0,5,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step69843 : Forces 13 101 10 [1,3,9,7,0,0,5,6,0,8,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d464a4a0524e4cf18a40a51852882942),(238,p 0x64c5a8a94940949c89a2948),(1191,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step127096 : Forces 13 101 11 [1,3,0,7,9,0,5,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127097 : Forces 13 101 11 [1,3,10,7,9,0,5,6,0,8,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step127098 : Forces 13 101 11 [1,3,0,7,9,10,5,6,0,8,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c98940a49c4a4c34518828c2),(527,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step127099 : Forces 13 101 11 [1,3,0,7,9,0,5,6,10,8,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step370591 : Forces 13 101 14 [1,3,0,7,9,0,5,6,0,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370592 : Forces 13 101 14 [1,3,13,7,9,0,5,6,0,8,10,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step370593 : Forces 13 101 14 [1,3,0,7,9,13,5,6,0,8,10,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step370594 : Forces 13 101 14 [1,3,0,7,9,0,5,6,13,8,10,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step291752 : Forces 13 101 13 [1,3,0,7,9,0,5,6,0,8,10,2] [] Required := by
  refine splitGap ?_ step370591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370592⟩, True.intro⟩, True.intro⟩, step370593⟩, True.intro⟩, True.intro⟩, step370594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201302 : Forces 13 101 12 [1,3,0,7,9,0,5,6,0,8,10,2] [] Required := by
  refine advance 10 12 ?_ step291752
  decide +kernel

theorem step127100 : Forces 13 101 11 [1,3,0,7,9,0,5,6,0,8,10,2] [] Required := by
  refine advance 6 8 ?_ step201302
  decide +kernel

theorem step69844 : Forces 13 101 10 [1,3,0,7,9,0,5,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step127096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127097⟩, True.intro⟩, True.intro⟩, step127098⟩, True.intro⟩, True.intro⟩, step127099⟩, True.intro⟩, step127100⟩, True.intro⟩
  decide +kernel

theorem step127101 : Forces 13 101 11 [1,3,0,7,0,9,5,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127102 : Forces 13 101 11 [1,3,10,7,0,9,5,6,0,8,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step127103 : Forces 13 101 11 [1,3,0,7,10,9,5,6,0,8,0,2] [] Required := by
  refine priced 9996 [(345,p 0x64c5a8c98940a49c4a4c34518828c2),(345,p 0x64c5a8c94940a49c4a4c34518828c2),(344,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step127104 : Forces 13 101 11 [1,3,0,7,0,9,5,6,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step127105 : Forces 13 101 11 [1,3,0,7,0,9,5,6,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step69845 : Forces 13 101 10 [1,3,0,7,0,9,5,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step127101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127102⟩, True.intro⟩, step127103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127104⟩, True.intro⟩, step127105⟩, True.intro⟩
  decide +kernel

theorem step69846 : Forces 13 101 10 [1,3,0,7,0,0,5,6,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step69847 : Forces 13 101 10 [1,3,0,7,0,0,5,6,0,8,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32635 : Forces 13 101 9 [1,3,0,7,0,0,5,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step69842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69843⟩, True.intro⟩, step69844⟩, step69845⟩, True.intro⟩, True.intro⟩, step69846⟩, True.intro⟩, step69847⟩, True.intro⟩
  decide +kernel

theorem step69848 : Forces 13 101 10 [1,3,0,7,0,0,5,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step69849 : Forces 13 101 10 [1,3,9,7,0,0,5,6,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step291753 : Forces 13 101 13 [1,3,0,7,9,0,5,6,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step291754 : Forces 13 101 13 [1,3,12,7,9,0,5,6,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step370595 : Forces 13 101 14 [1,3,0,7,9,12,5,6,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step370596 : Forces 13 101 14 [1,3,13,7,9,12,5,6,0,0,8,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step414901 : Forces 13 101 15 [1,3,0,7,9,12,5,6,13,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414902 : Forces 13 101 15 [1,3,14,7,9,12,5,6,13,0,8,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step414903 : Forces 13 101 15 [1,3,0,7,9,12,5,6,13,14,8,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step370597 : Forces 13 101 14 [1,3,0,7,9,12,5,6,13,0,8,2] [] Required := by
  refine splitGap ?_ step414901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370598 : Forces 13 101 14 [1,3,0,7,9,12,5,6,0,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step291755 : Forces 13 101 13 [1,3,0,7,9,12,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step370595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370597⟩, step370598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370599 : Forces 13 101 14 [1,3,0,7,9,0,5,6,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step370600 : Forces 13 101 14 [1,3,13,7,9,0,5,6,12,0,8,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step370601 : Forces 13 101 14 [1,3,0,7,9,13,5,6,12,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step370602 : Forces 13 101 14 [1,3,0,7,9,0,5,6,12,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step291756 : Forces 13 101 13 [1,3,0,7,9,0,5,6,12,0,8,2] [] Required := by
  refine splitGap ?_ step370599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370600⟩, True.intro⟩, True.intro⟩, step370601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370603 : Forces 13 101 14 [1,3,0,7,9,0,5,6,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370604 : Forces 13 101 14 [1,3,13,7,9,0,5,6,0,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step370605 : Forces 13 101 14 [1,3,0,7,9,13,5,6,0,12,8,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step414904 : Forces 13 101 15 [1,3,0,7,9,0,5,6,13,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step414905 : Forces 13 101 15 [1,3,14,7,9,0,5,6,13,12,8,2] [] Required := by
  refine collision 1 5 8 11 33 ?_
  decide +kernel

theorem step414906 : Forces 13 101 15 [1,3,0,7,9,14,5,6,13,12,8,2] [] Required := by
  refine collision 3 7 8 12 35 ?_
  decide +kernel

theorem step370606 : Forces 13 101 14 [1,3,0,7,9,0,5,6,13,12,8,2] [] Required := by
  refine splitGap ?_ step414904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414905⟩, True.intro⟩, True.intro⟩, step414906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291757 : Forces 13 101 13 [1,3,0,7,9,0,5,6,0,12,8,2] [] Required := by
  refine splitGap ?_ step370603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370604⟩, True.intro⟩, True.intro⟩, step370605⟩, True.intro⟩, True.intro⟩, step370606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201303 : Forces 13 101 12 [1,3,0,7,9,0,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step291753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291754⟩, True.intro⟩, True.intro⟩, step291755⟩, True.intro⟩, True.intro⟩, step291756⟩, step291757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127106 : Forces 13 101 11 [1,3,0,7,9,0,5,6,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step201303
  decide +kernel

theorem step69850 : Forces 13 101 10 [1,3,0,7,9,0,5,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127106
  decide +kernel

theorem step291758 : Forces 13 101 13 [1,3,0,7,0,9,5,6,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step291759 : Forces 13 101 13 [1,3,12,7,0,9,5,6,0,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step370607 : Forces 13 101 14 [1,3,0,7,12,9,5,6,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step370608 : Forces 13 101 14 [1,3,13,7,12,9,5,6,0,0,8,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step370609 : Forces 13 101 14 [1,3,0,7,12,9,5,6,13,0,8,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step370610 : Forces 13 101 14 [1,3,0,7,12,9,5,6,0,13,8,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step291760 : Forces 13 101 13 [1,3,0,7,12,9,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step370607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370609⟩, step370610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370611 : Forces 13 101 14 [1,3,0,7,0,9,5,6,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370612 : Forces 13 101 14 [1,3,13,7,0,9,5,6,12,0,8,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step370613 : Forces 13 101 14 [1,3,0,7,13,9,5,6,12,0,8,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step370614 : Forces 13 101 14 [1,3,0,7,0,9,5,6,12,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step291761 : Forces 13 101 13 [1,3,0,7,0,9,5,6,12,0,8,2] [] Required := by
  refine splitGap ?_ step370611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370612⟩, True.intro⟩, step370613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291762 : Forces 13 101 13 [1,3,0,7,0,9,5,6,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step201304 : Forces 13 101 12 [1,3,0,7,0,9,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step291758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291759⟩, True.intro⟩, step291760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291761⟩, step291762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127107 : Forces 13 101 11 [1,3,0,7,0,9,5,6,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step201304
  decide +kernel

theorem step69851 : Forces 13 101 10 [1,3,0,7,0,9,5,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127107
  decide +kernel

theorem step291763 : Forces 13 101 13 [1,3,0,7,0,0,5,6,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step291764 : Forces 13 101 13 [1,3,12,7,0,0,5,6,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step370615 : Forces 13 101 14 [1,3,0,7,12,0,5,6,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step370616 : Forces 13 101 14 [1,3,13,7,12,0,5,6,9,0,8,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step414907 : Forces 13 101 15 [1,3,0,7,12,13,5,6,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414908 : Forces 13 101 15 [1,3,14,7,12,13,5,6,9,0,8,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step414909 : Forces 13 101 15 [1,3,0,7,12,13,5,6,9,14,8,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step370617 : Forces 13 101 14 [1,3,0,7,12,13,5,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step414907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370618 : Forces 13 101 14 [1,3,0,7,12,0,5,6,9,13,8,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step291765 : Forces 13 101 13 [1,3,0,7,12,0,5,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step370615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370616⟩, True.intro⟩, True.intro⟩, step370617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370619 : Forces 13 101 14 [1,3,0,7,0,12,5,6,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370620 : Forces 13 101 14 [1,3,13,7,0,12,5,6,9,0,8,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step370621 : Forces 13 101 14 [1,3,0,7,13,12,5,6,9,0,8,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step370622 : Forces 13 101 14 [1,3,0,7,0,12,5,6,9,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step291766 : Forces 13 101 13 [1,3,0,7,0,12,5,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step370619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370620⟩, True.intro⟩, step370621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291767 : Forces 13 101 13 [1,3,0,7,0,0,5,6,9,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step201305 : Forces 13 101 12 [1,3,0,7,0,0,5,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step291763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291764⟩, True.intro⟩, step291765⟩, step291766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127108 : Forces 13 101 11 [1,3,0,7,0,0,5,6,9,0,8,2] [] Required := by
  refine advance 6 8 ?_ step201305
  decide +kernel

theorem step69852 : Forces 13 101 10 [1,3,0,7,0,0,5,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127108
  decide +kernel

theorem step291768 : Forces 13 101 13 [1,3,0,7,0,0,5,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step291769 : Forces 13 101 13 [1,3,12,7,0,0,5,6,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step291770 : Forces 13 101 13 [1,3,0,7,12,0,5,6,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step291771 : Forces 13 101 13 [1,3,0,7,0,12,5,6,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step291772 : Forces 13 101 13 [1,3,0,7,0,0,5,6,12,9,8,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step201306 : Forces 13 101 12 [1,3,0,7,0,0,5,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step291768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291769⟩, True.intro⟩, step291770⟩, step291771⟩, True.intro⟩, True.intro⟩, step291772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127109 : Forces 13 101 11 [1,3,0,7,0,0,5,6,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step201306
  decide +kernel

theorem step69853 : Forces 13 101 10 [1,3,0,7,0,0,5,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step127109
  decide +kernel

theorem step32636 : Forces 13 101 9 [1,3,0,7,0,0,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step69848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69849⟩, True.intro⟩, step69850⟩, step69851⟩, True.intro⟩, True.intro⟩, step69852⟩, step69853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14541 : Forces 13 101 8 [1,3,0,7,0,0,5,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step32630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32631⟩, True.intro⟩, step32632⟩, step32633⟩, True.intro⟩, True.intro⟩, step32634⟩, step32635⟩, step32636⟩, True.intro⟩
  decide +kernel

theorem step32637 : Forces 13 101 9 [1,3,0,0,7,0,5,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step32638 : Forces 13 101 9 [1,3,8,0,7,0,5,6,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step69854 : Forces 13 101 10 [1,3,0,8,7,0,5,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831439882c518828c2),(1,p 0x6596494a04a4e447314318824418820c2),(1,p 0x1965325281e318a1c318818c2)] ?_
  decide +kernel

theorem step69855 : Forces 13 101 10 [1,3,9,8,7,0,5,6,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c83143988),(1,p 0x6596494a04a4e4473143188),(1,p 0x1965325281e318a)] ?_
  decide +kernel

theorem step69856 : Forces 13 101 10 [1,3,0,8,7,9,5,6,0,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x32cb2625031271493094944a4844818840c2),(555,p 0xcb2c98940949c4a4c2c518828c2),(1389,p 0x325294)] ?_
  decide +kernel

theorem step69857 : Forces 13 101 10 [1,3,0,8,7,0,5,6,9,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step127110 : Forces 13 101 11 [1,3,0,8,7,0,5,6,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127111 : Forces 13 101 11 [1,3,10,8,7,0,5,6,0,9,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step127112 : Forces 13 101 11 [1,3,0,8,7,10,5,6,0,9,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step127113 : Forces 13 101 11 [1,3,0,8,7,0,5,6,10,9,0,2] [] Required := by
  refine priced 10000 [(833,p 0xc98b50c5a462d04c831439882c518828c2),(834,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step370623 : Forces 13 101 14 [1,3,0,8,7,0,5,6,0,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370624 : Forces 13 101 14 [1,3,13,8,7,0,5,6,0,9,10,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step414910 : Forces 13 101 15 [1,3,0,8,7,13,5,6,0,9,10,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414911 : Forces 13 101 15 [1,3,14,8,7,13,5,6,0,9,10,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step414912 : Forces 13 101 15 [1,3,0,8,7,13,5,6,14,9,10,2] [] Required := by
  refine collision 3 7 8 11 33 ?_
  decide +kernel

theorem step370625 : Forces 13 101 14 [1,3,0,8,7,13,5,6,0,9,10,2] [] Required := by
  refine splitGap ?_ step414910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370626 : Forces 13 101 14 [1,3,0,8,7,0,5,6,13,9,10,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step291773 : Forces 13 101 13 [1,3,0,8,7,0,5,6,0,9,10,2] [] Required := by
  refine splitGap ?_ step370623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370624⟩, True.intro⟩, True.intro⟩, step370625⟩, True.intro⟩, True.intro⟩, step370626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201307 : Forces 13 101 12 [1,3,0,8,7,0,5,6,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step291773
  decide +kernel

theorem step127114 : Forces 13 101 11 [1,3,0,8,7,0,5,6,0,9,10,2] [] Required := by
  refine advance 6 8 ?_ step201307
  decide +kernel

theorem step69858 : Forces 13 101 10 [1,3,0,8,7,0,5,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step127110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127111⟩, True.intro⟩, True.intro⟩, step127112⟩, True.intro⟩, True.intro⟩, step127113⟩, True.intro⟩, step127114⟩, True.intro⟩
  decide +kernel

theorem step69859 : Forces 13 101 10 [1,3,0,8,7,0,5,6,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32639 : Forces 13 101 9 [1,3,0,8,7,0,5,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step69854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69855⟩, True.intro⟩, True.intro⟩, step69856⟩, True.intro⟩, True.intro⟩, step69857⟩, step69858⟩, step69859⟩, True.intro⟩
  decide +kernel

theorem step32640 : Forces 13 101 9 [1,3,0,0,7,8,5,6,0,0,0,2] [] Required := by
  refine priced 4 [(1,p 0x19655252812938d24318818c2)] ?_
  decide +kernel

theorem step32641 : Forces 13 101 9 [1,3,0,0,7,0,5,6,8,0,0,2] [] Required := by
  refine priced 9999 [(952,p 0x659314918a40a51c992628f2c518828c2),(477,p 0x19294a0c63091c318818c2)] ?_
  decide +kernel

theorem step69860 : Forces 13 101 10 [1,3,0,0,7,0,5,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step127115 : Forces 13 101 11 [1,3,9,0,7,0,5,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step127116 : Forces 13 101 11 [1,3,9,10,7,0,5,6,0,8,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step127117 : Forces 13 101 11 [1,3,9,0,7,10,5,6,0,8,0,2] [] Required := by
  refine priced 10004 [(313,p 0x19316a326250312714930a49488e41872083902),(520,p 0x64c5a8a94940949c68a41852082902),(2396,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step127118 : Forces 13 101 11 [1,3,9,0,7,0,5,6,10,8,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step127119 : Forces 13 101 11 [1,3,9,0,7,0,5,6,0,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step69861 : Forces 13 101 10 [1,3,9,0,7,0,5,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step127115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127116⟩, True.intro⟩, step127117⟩, True.intro⟩, True.intro⟩, step127118⟩, True.intro⟩, step127119⟩, True.intro⟩
  decide +kernel

theorem step127120 : Forces 13 101 11 [1,3,0,9,7,0,5,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127121 : Forces 13 101 11 [1,3,10,9,7,0,5,6,0,8,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step127122 : Forces 13 101 11 [1,3,0,9,7,10,5,6,0,8,0,2] [] Required := by
  refine priced 33 [(1,p 0x19316a326250312714930a4944a483c718838c2),(2,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step127123 : Forces 13 101 11 [1,3,0,9,7,0,5,6,10,8,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step370627 : Forces 13 101 14 [1,3,0,9,7,0,5,6,0,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370628 : Forces 13 101 14 [1,3,13,9,7,0,5,6,0,8,10,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step370629 : Forces 13 101 14 [1,3,0,9,7,13,5,6,0,8,10,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step370630 : Forces 13 101 14 [1,3,0,9,7,0,5,6,13,8,10,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step291774 : Forces 13 101 13 [1,3,0,9,7,0,5,6,0,8,10,2] [] Required := by
  refine splitGap ?_ step370627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370628⟩, True.intro⟩, True.intro⟩, step370629⟩, True.intro⟩, True.intro⟩, step370630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201308 : Forces 13 101 12 [1,3,0,9,7,0,5,6,0,8,10,2] [] Required := by
  refine advance 10 12 ?_ step291774
  decide +kernel

theorem step127124 : Forces 13 101 11 [1,3,0,9,7,0,5,6,0,8,10,2] [] Required := by
  refine advance 6 8 ?_ step201308
  decide +kernel

theorem step69862 : Forces 13 101 10 [1,3,0,9,7,0,5,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step127120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127121⟩, True.intro⟩, True.intro⟩, step127122⟩, True.intro⟩, True.intro⟩, step127123⟩, True.intro⟩, step127124⟩, True.intro⟩
  decide +kernel

theorem step127125 : Forces 13 101 11 [1,3,0,0,7,9,5,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step127126 : Forces 13 101 11 [1,3,10,0,7,9,5,6,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step127127 : Forces 13 101 11 [1,3,0,10,7,9,5,6,0,8,0,2] [] Required := by
  refine priced 33 [(1,p 0x19316a326250312714930a4944a483c718838c2),(2,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step127128 : Forces 13 101 11 [1,3,0,0,7,9,5,6,10,8,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step127129 : Forces 13 101 11 [1,3,0,0,7,9,5,6,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step69863 : Forces 13 101 10 [1,3,0,0,7,9,5,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step127125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127126⟩, step127127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127128⟩, True.intro⟩, step127129⟩, True.intro⟩
  decide +kernel

theorem step69864 : Forces 13 101 10 [1,3,0,0,7,0,5,6,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step69865 : Forces 13 101 10 [1,3,0,0,7,0,5,6,0,8,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32642 : Forces 13 101 9 [1,3,0,0,7,0,5,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step69860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69861⟩, step69862⟩, True.intro⟩, step69863⟩, True.intro⟩, True.intro⟩, step69864⟩, True.intro⟩, step69865⟩, True.intro⟩
  decide +kernel

theorem step69866 : Forces 13 101 10 [1,3,0,0,7,0,5,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step69867 : Forces 13 101 10 [1,3,9,0,7,0,5,6,0,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step291775 : Forces 13 101 13 [1,3,0,9,7,0,5,6,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step291776 : Forces 13 101 13 [1,3,12,9,7,0,5,6,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step370631 : Forces 13 101 14 [1,3,0,9,7,12,5,6,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step370632 : Forces 13 101 14 [1,3,13,9,7,12,5,6,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step370633 : Forces 13 101 14 [1,3,0,9,7,12,5,6,13,0,8,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step370634 : Forces 13 101 14 [1,3,0,9,7,12,5,6,0,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step291777 : Forces 13 101 13 [1,3,0,9,7,12,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step370631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370633⟩, step370634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370635 : Forces 13 101 14 [1,3,0,9,7,0,5,6,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step370636 : Forces 13 101 14 [1,3,13,9,7,0,5,6,12,0,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step370637 : Forces 13 101 14 [1,3,0,9,7,13,5,6,12,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step370638 : Forces 13 101 14 [1,3,0,9,7,0,5,6,12,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step291778 : Forces 13 101 13 [1,3,0,9,7,0,5,6,12,0,8,2] [] Required := by
  refine splitGap ?_ step370635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370636⟩, True.intro⟩, True.intro⟩, step370637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370639 : Forces 13 101 14 [1,3,0,9,7,0,5,6,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370640 : Forces 13 101 14 [1,3,13,9,7,0,5,6,0,12,8,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step370641 : Forces 13 101 14 [1,3,0,9,7,13,5,6,0,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step414913 : Forces 13 101 15 [1,3,0,9,7,0,5,6,13,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step414914 : Forces 13 101 15 [1,3,14,9,7,0,5,6,13,12,8,2] [] Required := by
  refine collision 1 5 8 11 33 ?_
  decide +kernel

theorem step414915 : Forces 13 101 15 [1,3,0,9,7,14,5,6,13,12,8,2] [] Required := by
  refine collision 3 7 8 12 35 ?_
  decide +kernel

theorem step370642 : Forces 13 101 14 [1,3,0,9,7,0,5,6,13,12,8,2] [] Required := by
  refine splitGap ?_ step414913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414914⟩, True.intro⟩, True.intro⟩, step414915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291779 : Forces 13 101 13 [1,3,0,9,7,0,5,6,0,12,8,2] [] Required := by
  refine splitGap ?_ step370639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370640⟩, True.intro⟩, True.intro⟩, step370641⟩, True.intro⟩, True.intro⟩, step370642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201309 : Forces 13 101 12 [1,3,0,9,7,0,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step291775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291776⟩, True.intro⟩, True.intro⟩, step291777⟩, True.intro⟩, True.intro⟩, step291778⟩, step291779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127130 : Forces 13 101 11 [1,3,0,9,7,0,5,6,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step201309
  decide +kernel

theorem step69868 : Forces 13 101 10 [1,3,0,9,7,0,5,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127130
  decide +kernel

theorem step291780 : Forces 13 101 13 [1,3,0,0,7,9,5,6,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step291781 : Forces 13 101 13 [1,3,12,0,7,9,5,6,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step370643 : Forces 13 101 14 [1,3,0,12,7,9,5,6,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step370644 : Forces 13 101 14 [1,3,13,12,7,9,5,6,0,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step370645 : Forces 13 101 14 [1,3,0,12,7,9,5,6,13,0,8,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step370646 : Forces 13 101 14 [1,3,0,12,7,9,5,6,0,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step291782 : Forces 13 101 13 [1,3,0,12,7,9,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step370643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370645⟩, step370646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291783 : Forces 13 101 13 [1,3,0,0,7,9,5,6,12,0,8,2] [] Required := by
  refine priced 5001 [(139,p 0x326292314814a39134618830c2),(833,p 0xc94a48d1c318818c2),(278,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step291784 : Forces 13 101 13 [1,3,0,0,7,9,5,6,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step201310 : Forces 13 101 12 [1,3,0,0,7,9,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step291780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291781⟩, step291782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291783⟩, step291784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127131 : Forces 13 101 11 [1,3,0,0,7,9,5,6,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step201310
  decide +kernel

theorem step69869 : Forces 13 101 10 [1,3,0,0,7,9,5,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127131
  decide +kernel

theorem step291785 : Forces 13 101 13 [1,3,0,0,7,0,5,6,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step291786 : Forces 13 101 13 [1,3,12,0,7,0,5,6,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step370647 : Forces 13 101 14 [1,3,0,12,7,0,5,6,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step414916 : Forces 13 101 15 [1,3,13,12,7,0,5,6,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step414917 : Forces 13 101 15 [1,3,13,12,7,14,5,6,9,0,8,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step414918 : Forces 13 101 15 [1,3,13,12,7,0,5,6,9,14,8,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step370648 : Forces 13 101 14 [1,3,13,12,7,0,5,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step414916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370649 : Forces 13 101 14 [1,3,0,12,7,13,5,6,9,0,8,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step370650 : Forces 13 101 14 [1,3,0,12,7,0,5,6,9,13,8,2] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step291787 : Forces 13 101 13 [1,3,0,12,7,0,5,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step370647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370648⟩, True.intro⟩, True.intro⟩, step370649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370651 : Forces 13 101 14 [1,3,0,0,7,12,5,6,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step370652 : Forces 13 101 14 [1,3,13,0,7,12,5,6,9,0,8,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step370653 : Forces 13 101 14 [1,3,0,13,7,12,5,6,9,0,8,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step370654 : Forces 13 101 14 [1,3,0,0,7,12,5,6,9,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step291788 : Forces 13 101 13 [1,3,0,0,7,12,5,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step370651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370652⟩, step370653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291789 : Forces 13 101 13 [1,3,0,0,7,0,5,6,9,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step201311 : Forces 13 101 12 [1,3,0,0,7,0,5,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step291785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291786⟩, step291787⟩, True.intro⟩, step291788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127132 : Forces 13 101 11 [1,3,0,0,7,0,5,6,9,0,8,2] [] Required := by
  refine advance 6 8 ?_ step201311
  decide +kernel

theorem step69870 : Forces 13 101 10 [1,3,0,0,7,0,5,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127132
  decide +kernel

theorem step291790 : Forces 13 101 13 [1,3,0,0,7,0,5,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step370655 : Forces 13 101 14 [1,3,12,0,7,0,5,6,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step414919 : Forces 13 101 15 [1,3,12,13,7,0,5,6,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step414920 : Forces 13 101 15 [1,3,12,13,7,14,5,6,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step414921 : Forces 13 101 15 [1,3,12,13,7,0,5,6,14,9,8,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step370656 : Forces 13 101 14 [1,3,12,13,7,0,5,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step414919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414920⟩, True.intro⟩, True.intro⟩, step414921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370657 : Forces 13 101 14 [1,3,12,0,7,13,5,6,0,9,8,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step370658 : Forces 13 101 14 [1,3,12,0,7,0,5,6,13,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step291791 : Forces 13 101 13 [1,3,12,0,7,0,5,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step370655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370656⟩, True.intro⟩, step370657⟩, True.intro⟩, True.intro⟩, step370658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291792 : Forces 13 101 13 [1,3,0,12,7,0,5,6,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step291793 : Forces 13 101 13 [1,3,0,0,7,12,5,6,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step291794 : Forces 13 101 13 [1,3,0,0,7,0,5,6,12,9,8,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step201312 : Forces 13 101 12 [1,3,0,0,7,0,5,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step291790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291791⟩, step291792⟩, True.intro⟩, step291793⟩, True.intro⟩, True.intro⟩, step291794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127133 : Forces 13 101 11 [1,3,0,0,7,0,5,6,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step201312
  decide +kernel

theorem step69871 : Forces 13 101 10 [1,3,0,0,7,0,5,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step127133
  decide +kernel

theorem step32643 : Forces 13 101 9 [1,3,0,0,7,0,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step69866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69867⟩, step69868⟩, True.intro⟩, step69869⟩, True.intro⟩, True.intro⟩, step69870⟩, step69871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14542 : Forces 13 101 8 [1,3,0,0,7,0,5,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step32637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32638⟩, step32639⟩, True.intro⟩, step32640⟩, True.intro⟩, True.intro⟩, step32641⟩, step32642⟩, step32643⟩, True.intro⟩
  decide +kernel

end Pure13L101
