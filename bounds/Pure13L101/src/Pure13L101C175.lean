import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24482 : Forces 13 101 9 [1,2,0,6,0,0,0,7,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step24483 : Forces 13 101 9 [1,2,8,6,0,0,0,7,0,0,5,4] [] Required := by
  refine priced 9999 [(251,p 0x32c9894154d118a40c51862882942),(171,p 0x32c9894134d118a40c51862882942),(251,p 0x32c94941344f14a40a51852882942),(164,p 0x196494a09a278a520528c2944),(178,p 0x65525282689e2948),(105,p 0x65525282289a2948),(171,p 0x195494a08a2314a),(181,p 0x195494a089e314a),(101,p 0x194c94a089e314a),(4,p 0x6494a489e314a),(177,p 0x5c94a489e314a),(321,p 0x94a479a294a)] ?_
  decide +kernel

theorem step106161 : Forces 13 101 11 [1,2,0,6,8,0,0,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step106162 : Forces 13 101 11 [1,2,10,6,8,0,0,7,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step171424 : Forces 13 101 12 [1,2,0,6,8,10,0,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171425 : Forces 13 101 12 [1,2,11,6,8,10,0,7,0,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step171426 : Forces 13 101 12 [1,2,0,6,8,10,11,7,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step171427 : Forces 13 101 12 [1,2,0,6,8,10,0,7,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step259169 : Forces 13 101 13 [1,2,0,6,8,10,0,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step259170 : Forces 13 101 13 [1,2,12,6,8,10,0,7,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step351666 : Forces 13 101 14 [1,2,0,6,8,10,12,7,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step351667 : Forces 13 101 14 [1,2,13,6,8,10,12,7,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351668 : Forces 13 101 14 [1,2,0,6,8,10,12,7,13,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step259171 : Forces 13 101 13 [1,2,0,6,8,10,12,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step351666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351669 : Forces 13 101 14 [1,2,0,6,8,10,0,7,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step351670 : Forces 13 101 14 [1,2,13,6,8,10,0,7,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351671 : Forces 13 101 14 [1,2,0,6,8,10,13,7,12,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step259172 : Forces 13 101 13 [1,2,0,6,8,10,0,7,12,11,5,4] [] Required := by
  refine splitGap ?_ step351669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171428 : Forces 13 101 12 [1,2,0,6,8,10,0,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step259169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259171⟩, True.intro⟩, step259172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106163 : Forces 13 101 11 [1,2,0,6,8,10,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step171424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171426⟩, True.intro⟩, step171427⟩, step171428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171429 : Forces 13 101 12 [1,2,0,6,8,0,10,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171430 : Forces 13 101 12 [1,2,11,6,8,0,10,7,0,0,5,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step259173 : Forces 13 101 13 [1,2,0,6,8,11,10,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259174 : Forces 13 101 13 [1,2,12,6,8,11,10,7,0,0,5,4] [] Required := by
  refine collision 1 5 5 8 28 ?_
  decide +kernel

theorem step259175 : Forces 13 101 13 [1,2,0,6,8,11,10,7,12,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step259176 : Forces 13 101 13 [1,2,0,6,8,11,10,7,0,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171431 : Forces 13 101 12 [1,2,0,6,8,11,10,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step259173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259175⟩, step259176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259177 : Forces 13 101 13 [1,2,0,6,8,0,10,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259178 : Forces 13 101 13 [1,2,12,6,8,0,10,7,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step351672 : Forces 13 101 14 [1,2,0,6,8,12,10,7,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351673 : Forces 13 101 14 [1,2,13,6,8,12,10,7,11,0,5,4] [] Required := by
  refine collision 1 5 5 8 29 ?_
  decide +kernel

theorem step351674 : Forces 13 101 14 [1,2,0,6,8,12,10,7,11,13,5,4] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step259179 : Forces 13 101 13 [1,2,0,6,8,12,10,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step351672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259180 : Forces 13 101 13 [1,2,0,6,8,0,10,7,11,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step171432 : Forces 13 101 12 [1,2,0,6,8,0,10,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step259177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259178⟩, True.intro⟩, True.intro⟩, step259179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259181 : Forces 13 101 13 [1,2,0,6,8,0,10,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step259182 : Forces 13 101 13 [1,2,12,6,8,0,10,7,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step259183 : Forces 13 101 13 [1,2,0,6,8,12,10,7,0,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step351675 : Forces 13 101 14 [1,2,0,6,8,0,10,7,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step351676 : Forces 13 101 14 [1,2,13,6,8,0,10,7,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351677 : Forces 13 101 14 [1,2,0,6,8,13,10,7,12,11,5,4] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step259184 : Forces 13 101 13 [1,2,0,6,8,0,10,7,12,11,5,4] [] Required := by
  refine splitGap ?_ step351675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351676⟩, True.intro⟩, True.intro⟩, step351677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171433 : Forces 13 101 12 [1,2,0,6,8,0,10,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step259181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259182⟩, True.intro⟩, True.intro⟩, step259183⟩, True.intro⟩, True.intro⟩, step259184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106164 : Forces 13 101 11 [1,2,0,6,8,0,10,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step171429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171430⟩, True.intro⟩, True.intro⟩, step171431⟩, True.intro⟩, True.intro⟩, step171432⟩, step171433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171434 : Forces 13 101 12 [1,2,0,6,8,0,0,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step171435 : Forces 13 101 12 [1,2,11,6,8,0,0,7,10,0,5,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step259185 : Forces 13 101 13 [1,2,0,6,8,11,0,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259186 : Forces 13 101 13 [1,2,12,6,8,11,0,7,10,0,5,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step259187 : Forces 13 101 13 [1,2,0,6,8,11,12,7,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step259188 : Forces 13 101 13 [1,2,0,6,8,11,0,7,10,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step171436 : Forces 13 101 12 [1,2,0,6,8,11,0,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step259185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259187⟩, True.intro⟩, True.intro⟩, step259188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259189 : Forces 13 101 13 [1,2,0,6,8,0,11,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259190 : Forces 13 101 13 [1,2,12,6,8,0,11,7,10,0,5,4] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step351678 : Forces 13 101 14 [1,2,0,6,8,12,11,7,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351679 : Forces 13 101 14 [1,2,13,6,8,12,11,7,10,0,5,4] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step351680 : Forces 13 101 14 [1,2,0,6,8,12,11,7,10,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step259191 : Forces 13 101 13 [1,2,0,6,8,12,11,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step351678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259192 : Forces 13 101 13 [1,2,0,6,8,0,11,7,10,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step171437 : Forces 13 101 12 [1,2,0,6,8,0,11,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step259189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259190⟩, True.intro⟩, True.intro⟩, step259191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259193 : Forces 13 101 13 [1,2,0,6,8,0,0,7,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step259194 : Forces 13 101 13 [1,2,12,6,8,0,0,7,10,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step259195 : Forces 13 101 13 [1,2,0,6,8,12,0,7,10,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step259196 : Forces 13 101 13 [1,2,0,6,8,0,12,7,10,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step171438 : Forces 13 101 12 [1,2,0,6,8,0,0,7,10,11,5,4] [] Required := by
  refine splitGap ?_ step259193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259194⟩, True.intro⟩, True.intro⟩, step259195⟩, step259196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106165 : Forces 13 101 11 [1,2,0,6,8,0,0,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step171434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171435⟩, True.intro⟩, True.intro⟩, step171436⟩, step171437⟩, True.intro⟩, True.intro⟩, step171438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171439 : Forces 13 101 12 [1,2,0,6,8,0,0,7,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step171440 : Forces 13 101 12 [1,2,11,6,8,0,0,7,0,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step171441 : Forces 13 101 12 [1,2,0,6,8,11,0,7,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step259197 : Forces 13 101 13 [1,2,0,6,8,0,11,7,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step259198 : Forces 13 101 13 [1,2,12,6,8,0,11,7,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step351681 : Forces 13 101 14 [1,2,0,6,8,12,11,7,0,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step351682 : Forces 13 101 14 [1,2,13,6,8,12,11,7,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step351683 : Forces 13 101 14 [1,2,0,6,8,12,11,7,13,10,5,4] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step259199 : Forces 13 101 13 [1,2,0,6,8,12,11,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step351681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259200 : Forces 13 101 13 [1,2,0,6,8,0,11,7,12,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step171442 : Forces 13 101 12 [1,2,0,6,8,0,11,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step259197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259198⟩, True.intro⟩, True.intro⟩, step259199⟩, True.intro⟩, True.intro⟩, step259200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259201 : Forces 13 101 13 [1,2,0,6,8,0,0,7,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step259202 : Forces 13 101 13 [1,2,12,6,8,0,0,7,11,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259203 : Forces 13 101 13 [1,2,0,6,8,12,0,7,11,10,5,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step259204 : Forces 13 101 13 [1,2,0,6,8,0,12,7,11,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step171443 : Forces 13 101 12 [1,2,0,6,8,0,0,7,11,10,5,4] [] Required := by
  refine splitGap ?_ step259201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259202⟩, True.intro⟩, True.intro⟩, step259203⟩, step259204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106166 : Forces 13 101 11 [1,2,0,6,8,0,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step171439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171440⟩, True.intro⟩, True.intro⟩, step171441⟩, step171442⟩, True.intro⟩, step171443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54944 : Forces 13 101 10 [1,2,0,6,8,0,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step106161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106162⟩, True.intro⟩, True.intro⟩, step106163⟩, step106164⟩, True.intro⟩, step106165⟩, step106166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24484 : Forces 13 101 9 [1,2,0,6,8,0,0,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54944
  decide +kernel

theorem step106167 : Forces 13 101 11 [1,2,0,6,0,8,0,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106168 : Forces 13 101 11 [1,2,10,6,0,8,0,7,0,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step171444 : Forces 13 101 12 [1,2,0,6,10,8,0,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171445 : Forces 13 101 12 [1,2,11,6,10,8,0,7,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step171446 : Forces 13 101 12 [1,2,0,6,10,8,11,7,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step171447 : Forces 13 101 12 [1,2,0,6,10,8,0,7,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step171448 : Forces 13 101 12 [1,2,0,6,10,8,0,7,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106169 : Forces 13 101 11 [1,2,0,6,10,8,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step171444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171446⟩, True.intro⟩, step171447⟩, step171448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171449 : Forces 13 101 12 [1,2,0,6,0,8,10,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step171450 : Forces 13 101 12 [1,2,11,6,0,8,10,7,0,0,5,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step171451 : Forces 13 101 12 [1,2,0,6,11,8,10,7,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step171452 : Forces 13 101 12 [1,2,0,6,0,8,10,7,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step259205 : Forces 13 101 13 [1,2,0,6,0,8,10,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step259206 : Forces 13 101 13 [1,2,12,6,0,8,10,7,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step259207 : Forces 13 101 13 [1,2,0,6,12,8,10,7,0,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step351684 : Forces 13 101 14 [1,2,0,6,0,8,10,7,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step351685 : Forces 13 101 14 [1,2,13,6,0,8,10,7,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351686 : Forces 13 101 14 [1,2,0,6,13,8,10,7,12,11,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step259208 : Forces 13 101 13 [1,2,0,6,0,8,10,7,12,11,5,4] [] Required := by
  refine splitGap ?_ step351684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351685⟩, True.intro⟩, step351686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171453 : Forces 13 101 12 [1,2,0,6,0,8,10,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step259205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259206⟩, True.intro⟩, step259207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106170 : Forces 13 101 11 [1,2,0,6,0,8,10,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step171449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171450⟩, True.intro⟩, step171451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171452⟩, step171453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171454 : Forces 13 101 12 [1,2,0,6,0,8,0,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step171455 : Forces 13 101 12 [1,2,11,6,0,8,0,7,10,0,5,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step171456 : Forces 13 101 12 [1,2,0,6,11,8,0,7,10,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step259209 : Forces 13 101 13 [1,2,0,6,0,8,11,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259210 : Forces 13 101 13 [1,2,12,6,0,8,11,7,10,0,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step259211 : Forces 13 101 13 [1,2,0,6,12,8,11,7,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step259212 : Forces 13 101 13 [1,2,0,6,0,8,11,7,10,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step171457 : Forces 13 101 12 [1,2,0,6,0,8,11,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step259209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259210⟩, True.intro⟩, step259211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259213 : Forces 13 101 13 [1,2,0,6,0,8,0,7,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step259214 : Forces 13 101 13 [1,2,12,6,0,8,0,7,10,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step259215 : Forces 13 101 13 [1,2,0,6,12,8,0,7,10,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step259216 : Forces 13 101 13 [1,2,0,6,0,8,12,7,10,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step171458 : Forces 13 101 12 [1,2,0,6,0,8,0,7,10,11,5,4] [] Required := by
  refine splitGap ?_ step259213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259214⟩, True.intro⟩, step259215⟩, True.intro⟩, step259216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106171 : Forces 13 101 11 [1,2,0,6,0,8,0,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step171454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171455⟩, True.intro⟩, step171456⟩, True.intro⟩, step171457⟩, True.intro⟩, True.intro⟩, step171458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171459 : Forces 13 101 12 [1,2,0,6,0,8,0,7,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step171460 : Forces 13 101 12 [1,2,11,6,0,8,0,7,0,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step171461 : Forces 13 101 12 [1,2,0,6,11,8,0,7,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step171462 : Forces 13 101 12 [1,2,0,6,0,8,11,7,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step259217 : Forces 13 101 13 [1,2,0,6,0,8,0,7,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step259218 : Forces 13 101 13 [1,2,12,6,0,8,0,7,11,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259219 : Forces 13 101 13 [1,2,0,6,12,8,0,7,11,10,5,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step259220 : Forces 13 101 13 [1,2,0,6,0,8,12,7,11,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step171463 : Forces 13 101 12 [1,2,0,6,0,8,0,7,11,10,5,4] [] Required := by
  refine splitGap ?_ step259217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259218⟩, True.intro⟩, step259219⟩, True.intro⟩, step259220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106172 : Forces 13 101 11 [1,2,0,6,0,8,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step171459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171460⟩, True.intro⟩, step171461⟩, True.intro⟩, step171462⟩, True.intro⟩, step171463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54945 : Forces 13 101 10 [1,2,0,6,0,8,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step106167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106168⟩, True.intro⟩, step106169⟩, True.intro⟩, step106170⟩, True.intro⟩, step106171⟩, step106172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24485 : Forces 13 101 9 [1,2,0,6,0,8,0,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54945
  decide +kernel

theorem step106173 : Forces 13 101 11 [1,2,0,6,0,0,8,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step106174 : Forces 13 101 11 [1,2,10,6,0,0,8,7,0,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step171464 : Forces 13 101 12 [1,2,0,6,10,0,8,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171465 : Forces 13 101 12 [1,2,11,6,10,0,8,7,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step259221 : Forces 13 101 13 [1,2,0,6,10,11,8,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259222 : Forces 13 101 13 [1,2,12,6,10,11,8,7,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step259223 : Forces 13 101 13 [1,2,0,6,10,11,8,7,12,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step259224 : Forces 13 101 13 [1,2,0,6,10,11,8,7,0,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step171466 : Forces 13 101 12 [1,2,0,6,10,11,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step259221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259223⟩, step259224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259225 : Forces 13 101 13 [1,2,0,6,10,0,8,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259226 : Forces 13 101 13 [1,2,12,6,10,0,8,7,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step351687 : Forces 13 101 14 [1,2,0,6,10,12,8,7,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351688 : Forces 13 101 14 [1,2,13,6,10,12,8,7,11,0,5,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step351689 : Forces 13 101 14 [1,2,0,6,10,12,8,7,11,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step259227 : Forces 13 101 13 [1,2,0,6,10,12,8,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step351687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259228 : Forces 13 101 13 [1,2,0,6,10,0,8,7,11,12,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step171467 : Forces 13 101 12 [1,2,0,6,10,0,8,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step259225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259226⟩, True.intro⟩, True.intro⟩, step259227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171468 : Forces 13 101 12 [1,2,0,6,10,0,8,7,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106175 : Forces 13 101 11 [1,2,0,6,10,0,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step171464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171465⟩, True.intro⟩, True.intro⟩, step171466⟩, True.intro⟩, True.intro⟩, step171467⟩, step171468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171469 : Forces 13 101 12 [1,2,0,6,0,10,8,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step171470 : Forces 13 101 12 [1,2,11,6,0,10,8,7,0,0,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(1667,p 0x94a4314a),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step259229 : Forces 13 101 13 [1,2,0,6,11,10,8,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259230 : Forces 13 101 13 [1,2,12,6,11,10,8,7,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step259231 : Forces 13 101 13 [1,2,0,6,11,10,8,7,12,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step259232 : Forces 13 101 13 [1,2,0,6,11,10,8,7,0,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step171471 : Forces 13 101 12 [1,2,0,6,11,10,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step259229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259231⟩, step259232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171472 : Forces 13 101 12 [1,2,0,6,0,10,8,7,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step259233 : Forces 13 101 13 [1,2,0,6,0,10,8,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step259234 : Forces 13 101 13 [1,2,12,6,0,10,8,7,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step259235 : Forces 13 101 13 [1,2,0,6,12,10,8,7,0,11,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step351690 : Forces 13 101 14 [1,2,0,6,0,10,8,7,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step351691 : Forces 13 101 14 [1,2,13,6,0,10,8,7,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351692 : Forces 13 101 14 [1,2,0,6,13,10,8,7,12,11,5,4] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step259236 : Forces 13 101 13 [1,2,0,6,0,10,8,7,12,11,5,4] [] Required := by
  refine splitGap ?_ step351690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351691⟩, True.intro⟩, step351692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171473 : Forces 13 101 12 [1,2,0,6,0,10,8,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step259233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259234⟩, True.intro⟩, step259235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106176 : Forces 13 101 11 [1,2,0,6,0,10,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step171469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171470⟩, True.intro⟩, step171471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171472⟩, step171473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171474 : Forces 13 101 12 [1,2,0,6,0,0,8,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step171475 : Forces 13 101 12 [1,2,11,6,0,0,8,7,10,0,5,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step171476 : Forces 13 101 12 [1,2,0,6,11,0,8,7,10,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step259237 : Forces 13 101 13 [1,2,0,6,0,11,8,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259238 : Forces 13 101 13 [1,2,12,6,0,11,8,7,10,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step351693 : Forces 13 101 14 [1,2,0,6,12,11,8,7,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351694 : Forces 13 101 14 [1,2,13,6,12,11,8,7,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step351695 : Forces 13 101 14 [1,2,0,6,12,11,8,7,10,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step259239 : Forces 13 101 13 [1,2,0,6,12,11,8,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step351693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259240 : Forces 13 101 13 [1,2,0,6,0,11,8,7,10,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step171477 : Forces 13 101 12 [1,2,0,6,0,11,8,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step259237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259238⟩, True.intro⟩, step259239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171478 : Forces 13 101 12 [1,2,0,6,0,0,8,7,10,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step106177 : Forces 13 101 11 [1,2,0,6,0,0,8,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step171474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171475⟩, True.intro⟩, step171476⟩, step171477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106178 : Forces 13 101 11 [1,2,0,6,0,0,8,7,0,10,5,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step54946 : Forces 13 101 10 [1,2,0,6,0,0,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step106173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106174⟩, True.intro⟩, step106175⟩, step106176⟩, True.intro⟩, True.intro⟩, step106177⟩, step106178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24486 : Forces 13 101 9 [1,2,0,6,0,0,8,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54946
  decide +kernel

theorem step106179 : Forces 13 101 11 [1,2,0,6,0,0,0,7,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step106180 : Forces 13 101 11 [1,2,10,6,0,0,0,7,8,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step171479 : Forces 13 101 12 [1,2,0,6,10,0,0,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step171480 : Forces 13 101 12 [1,2,11,6,10,0,0,7,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step259241 : Forces 13 101 13 [1,2,0,6,10,11,0,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259242 : Forces 13 101 13 [1,2,12,6,10,11,0,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step259243 : Forces 13 101 13 [1,2,0,6,10,11,12,7,8,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step259244 : Forces 13 101 13 [1,2,0,6,10,11,0,7,8,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step171481 : Forces 13 101 12 [1,2,0,6,10,11,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step259241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259243⟩, True.intro⟩, True.intro⟩, step259244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259245 : Forces 13 101 13 [1,2,0,6,10,0,11,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259246 : Forces 13 101 13 [1,2,12,6,10,0,11,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step351696 : Forces 13 101 14 [1,2,0,6,10,12,11,7,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351697 : Forces 13 101 14 [1,2,13,6,10,12,11,7,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step351698 : Forces 13 101 14 [1,2,0,6,10,12,11,7,8,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step259247 : Forces 13 101 13 [1,2,0,6,10,12,11,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step351696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259248 : Forces 13 101 13 [1,2,0,6,10,0,11,7,8,12,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step171482 : Forces 13 101 12 [1,2,0,6,10,0,11,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step259245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259246⟩, True.intro⟩, True.intro⟩, step259247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171483 : Forces 13 101 12 [1,2,0,6,10,0,0,7,8,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106181 : Forces 13 101 11 [1,2,0,6,10,0,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step171479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171480⟩, True.intro⟩, True.intro⟩, step171481⟩, step171482⟩, True.intro⟩, True.intro⟩, step171483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171484 : Forces 13 101 12 [1,2,0,6,0,10,0,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step171485 : Forces 13 101 12 [1,2,11,6,0,10,0,7,8,0,5,4] [] Required := by
  refine priced 8 [(1,p 0xc94a49320e61a3148),(1,p 0xc94a4911ce61a3148)] ?_
  decide +kernel

theorem step259249 : Forces 13 101 13 [1,2,0,6,11,10,0,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259250 : Forces 13 101 13 [1,2,12,6,11,10,0,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step259251 : Forces 13 101 13 [1,2,0,6,11,10,12,7,8,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step259252 : Forces 13 101 13 [1,2,0,6,11,10,0,7,8,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step171486 : Forces 13 101 12 [1,2,0,6,11,10,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step259249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259251⟩, True.intro⟩, True.intro⟩, step259252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259253 : Forces 13 101 13 [1,2,0,6,0,10,11,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259254 : Forces 13 101 13 [1,2,12,6,0,10,11,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step259255 : Forces 13 101 13 [1,2,0,6,12,10,11,7,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step259256 : Forces 13 101 13 [1,2,0,6,0,10,11,7,8,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171487 : Forces 13 101 12 [1,2,0,6,0,10,11,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step259253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259254⟩, True.intro⟩, step259255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171488 : Forces 13 101 12 [1,2,0,6,0,10,0,7,8,11,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106182 : Forces 13 101 11 [1,2,0,6,0,10,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step171484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171485⟩, True.intro⟩, step171486⟩, True.intro⟩, step171487⟩, True.intro⟩, True.intro⟩, step171488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171489 : Forces 13 101 12 [1,2,0,6,0,0,10,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step171490 : Forces 13 101 12 [1,2,11,6,0,0,10,7,8,0,5,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step171491 : Forces 13 101 12 [1,2,0,6,11,0,10,7,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step259257 : Forces 13 101 13 [1,2,0,6,0,11,10,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259258 : Forces 13 101 13 [1,2,12,6,0,11,10,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step351699 : Forces 13 101 14 [1,2,0,6,12,11,10,7,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351700 : Forces 13 101 14 [1,2,13,6,12,11,10,7,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step351701 : Forces 13 101 14 [1,2,0,6,12,11,10,7,8,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step259259 : Forces 13 101 13 [1,2,0,6,12,11,10,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step351699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259260 : Forces 13 101 13 [1,2,0,6,0,11,10,7,8,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171492 : Forces 13 101 12 [1,2,0,6,0,11,10,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step259257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259258⟩, True.intro⟩, step259259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171493 : Forces 13 101 12 [1,2,0,6,0,0,10,7,8,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step106183 : Forces 13 101 11 [1,2,0,6,0,0,10,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step171489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171490⟩, True.intro⟩, step171491⟩, step171492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106184 : Forces 13 101 11 [1,2,0,6,0,0,0,7,8,10,5,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step54947 : Forces 13 101 10 [1,2,0,6,0,0,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step106179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106180⟩, True.intro⟩, step106181⟩, step106182⟩, step106183⟩, True.intro⟩, True.intro⟩, step106184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24487 : Forces 13 101 9 [1,2,0,6,0,0,0,7,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54947
  decide +kernel

theorem step106185 : Forces 13 101 11 [1,2,0,6,0,0,0,7,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step106186 : Forces 13 101 11 [1,2,10,6,0,0,0,7,0,8,5,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step171494 : Forces 13 101 12 [1,2,0,6,10,0,0,7,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step171495 : Forces 13 101 12 [1,2,11,6,10,0,0,7,0,8,5,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step259261 : Forces 13 101 13 [1,2,0,6,10,11,0,7,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step259262 : Forces 13 101 13 [1,2,12,6,10,11,0,7,0,8,5,4] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step405146 : Forces 13 101 15 [1,2,0,6,10,11,12,7,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405147 : Forces 13 101 15 [1,2,14,6,10,11,12,7,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step405148 : Forces 13 101 15 [1,2,0,6,10,11,12,7,14,8,5,4] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step351702 : Forces 13 101 14 [1,2,0,6,10,11,12,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step405146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259263 : Forces 13 101 13 [1,2,0,6,10,11,12,7,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step351702
  decide +kernel

theorem step259264 : Forces 13 101 13 [1,2,0,6,10,11,0,7,12,8,5,4] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step171496 : Forces 13 101 12 [1,2,0,6,10,11,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step259261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259263⟩, True.intro⟩, step259264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259265 : Forces 13 101 13 [1,2,0,6,10,0,11,7,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step259266 : Forces 13 101 13 [1,2,12,6,10,0,11,7,0,8,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step405149 : Forces 13 101 15 [1,2,0,6,10,12,11,7,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405150 : Forces 13 101 15 [1,2,14,6,10,12,11,7,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step405151 : Forces 13 101 15 [1,2,0,6,10,12,11,7,14,8,5,4] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step351703 : Forces 13 101 14 [1,2,0,6,10,12,11,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step405149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259267 : Forces 13 101 13 [1,2,0,6,10,12,11,7,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step351703
  decide +kernel

theorem step259268 : Forces 13 101 13 [1,2,0,6,10,0,11,7,12,8,5,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step171497 : Forces 13 101 12 [1,2,0,6,10,0,11,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step259265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259266⟩, True.intro⟩, True.intro⟩, step259267⟩, True.intro⟩, True.intro⟩, step259268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171498 : Forces 13 101 12 [1,2,0,6,10,0,0,7,11,8,5,4] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step106187 : Forces 13 101 11 [1,2,0,6,10,0,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step171494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171495⟩, True.intro⟩, True.intro⟩, step171496⟩, step171497⟩, True.intro⟩, step171498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171499 : Forces 13 101 12 [1,2,0,6,0,10,0,7,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step171500 : Forces 13 101 12 [1,2,11,6,0,10,0,7,0,8,5,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step171501 : Forces 13 101 12 [1,2,0,6,11,10,0,7,0,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step259269 : Forces 13 101 13 [1,2,0,6,0,10,11,7,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step259270 : Forces 13 101 13 [1,2,12,6,0,10,11,7,0,8,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step259271 : Forces 13 101 13 [1,2,0,6,12,10,11,7,0,8,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step259272 : Forces 13 101 13 [1,2,0,6,0,10,11,7,12,8,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step171502 : Forces 13 101 12 [1,2,0,6,0,10,11,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step259269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259270⟩, True.intro⟩, step259271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171503 : Forces 13 101 12 [1,2,0,6,0,10,0,7,11,8,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106188 : Forces 13 101 11 [1,2,0,6,0,10,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step171499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171500⟩, True.intro⟩, step171501⟩, True.intro⟩, step171502⟩, True.intro⟩, step171503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106189 : Forces 13 101 11 [1,2,0,6,0,0,10,7,0,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step106190 : Forces 13 101 11 [1,2,0,6,0,0,0,7,10,8,5,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step54948 : Forces 13 101 10 [1,2,0,6,0,0,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step106185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106186⟩, True.intro⟩, step106187⟩, step106188⟩, step106189⟩, True.intro⟩, step106190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24488 : Forces 13 101 9 [1,2,0,6,0,0,0,7,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step54948
  decide +kernel

theorem step11042 : Forces 13 101 8 [1,2,0,6,0,0,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step24482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24483⟩, True.intro⟩, step24484⟩, step24485⟩, step24486⟩, True.intro⟩, step24487⟩, step24488⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
