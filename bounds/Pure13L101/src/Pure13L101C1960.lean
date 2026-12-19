import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46772 : Forces 13 101 9 [3,1,0,7,0,0,6,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step46773 : Forces 13 101 9 [3,1,8,7,0,0,6,5,0,0,0,2] [] Required := by
  refine priced 10001 [(411,p 0x65964c4a0524e4d118a40c51852882942),(222,p 0x65964c4a04a4e4d118a40c51852882942),(126,p 0x65964b4a04a4e45118a40a51852882942),(159,p 0x6595ca4a04a4e45114a40a51852882942),(601,p 0x19653252822314a),(32,p 0x1965325281a294a),(31,p 0x65525291a294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step46774 : Forces 13 101 9 [3,1,0,7,8,0,6,5,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0x65964c4a05a4e4c831441882c518828c2),(222,p 0x65964b4a0524e44831441882c518828c2),(445,p 0x65964a4a0524e44831441882c518828c2),(222,p 0x65964a4a0524e44831439882c518828c2),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step95966 : Forces 13 101 10 [3,1,0,7,0,8,6,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step95967 : Forces 13 101 10 [3,1,9,7,0,8,6,5,0,0,0,2] [] Required := by
  refine priced 10007 [(216,p 0x32cb26250292714931320a41051882883942),(258,p 0x65954a4a04a4e25261e2948),(431,p 0x1965525281a2948),(259,p 0x6595494a0314a),(733,p 0x6575494a0314a),(689,p 0x6574c94a0314a)] ?_
  decide +kernel

theorem step95968 : Forces 13 101 10 [3,1,0,7,9,8,6,5,0,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0xcb2c98940949c4a4c2c518828c2),(834,p 0x32ca64a501c318818c2)] ?_
  decide +kernel

theorem step95969 : Forces 13 101 10 [3,1,0,7,0,8,6,5,9,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step95970 : Forces 13 101 10 [3,1,0,7,0,8,6,5,0,9,0,2] [] Required := by
  refine priced 10002 [(476,p 0x3262d464c4a0524e25262241482c518828c2),(953,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step95971 : Forces 13 101 10 [3,1,0,7,0,8,6,5,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step46775 : Forces 13 101 9 [3,1,0,7,0,8,6,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step95966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95967⟩, True.intro⟩, step95968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95969⟩, step95970⟩, step95971⟩, True.intro⟩
  decide +kernel

theorem step46776 : Forces 13 101 9 [3,1,0,7,0,0,6,5,8,0,0,2] [] Required := by
  refine priced 10000 [(758,p 0x659314918a40a51c9a239482c518828c2),(151,p 0x659314914a40a51c9a239482c518828c2),(303,p 0x1964a52489a294824418820c2),(606,p 0xb5ac318c)] ?_
  decide +kernel

theorem step95972 : Forces 13 101 10 [3,1,0,7,0,0,6,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step95973 : Forces 13 101 10 [3,1,9,7,0,0,6,5,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step95974 : Forces 13 101 10 [3,1,0,7,9,0,6,5,0,8,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step160674 : Forces 13 101 11 [3,1,0,7,0,9,6,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160675 : Forces 13 101 11 [3,1,10,7,0,9,6,5,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step160676 : Forces 13 101 11 [3,1,0,7,10,9,6,5,0,8,0,2] [] Required := by
  refine priced 15 [(1,p 0xc98b519312818938a4984a4a3c718838c2)] ?_
  decide +kernel

theorem step160677 : Forces 13 101 11 [3,1,0,7,0,9,6,5,10,8,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step160678 : Forces 13 101 11 [3,1,0,7,0,9,6,5,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step95975 : Forces 13 101 10 [3,1,0,7,0,9,6,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step160674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160675⟩, True.intro⟩, step160676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160677⟩, True.intro⟩, step160678⟩, True.intro⟩
  decide +kernel

theorem step95976 : Forces 13 101 10 [3,1,0,7,0,0,6,5,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step95977 : Forces 13 101 10 [3,1,0,7,0,0,6,5,0,8,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step46777 : Forces 13 101 9 [3,1,0,7,0,0,6,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step95972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95973⟩, True.intro⟩, step95974⟩, step95975⟩, True.intro⟩, True.intro⟩, step95976⟩, True.intro⟩, step95977⟩, True.intro⟩
  decide +kernel

theorem step95978 : Forces 13 101 10 [3,1,0,7,0,0,6,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step95979 : Forces 13 101 10 [3,1,9,7,0,0,6,5,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step341286 : Forces 13 101 13 [3,1,0,7,9,0,6,5,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step341287 : Forces 13 101 13 [3,1,12,7,9,0,6,5,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step341288 : Forces 13 101 13 [3,1,0,7,9,12,6,5,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x32c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step341289 : Forces 13 101 13 [3,1,0,7,9,0,6,5,12,0,8,2] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520528e4c831441882c518828c2),(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step399830 : Forces 13 101 14 [3,1,0,7,9,0,6,5,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399831 : Forces 13 101 14 [3,1,13,7,9,0,6,5,0,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step399832 : Forces 13 101 14 [3,1,0,7,9,13,6,5,0,12,8,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step399833 : Forces 13 101 14 [3,1,0,7,9,0,6,5,13,12,8,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step341290 : Forces 13 101 13 [3,1,0,7,9,0,6,5,0,12,8,2] [] Required := by
  refine splitGap ?_ step399830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399831⟩, True.intro⟩, True.intro⟩, step399832⟩, True.intro⟩, True.intro⟩, step399833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245317 : Forces 13 101 12 [3,1,0,7,9,0,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step341286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341287⟩, True.intro⟩, True.intro⟩, step341288⟩, True.intro⟩, True.intro⟩, step341289⟩, step341290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160679 : Forces 13 101 11 [3,1,0,7,9,0,6,5,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step245317
  decide +kernel

theorem step95980 : Forces 13 101 10 [3,1,0,7,9,0,6,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160679
  decide +kernel

theorem step341291 : Forces 13 101 13 [3,1,0,7,0,9,6,5,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step341292 : Forces 13 101 13 [3,1,12,7,0,9,6,5,0,0,8,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step399834 : Forces 13 101 14 [3,1,0,7,12,9,6,5,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step399835 : Forces 13 101 14 [3,1,13,7,12,9,6,5,0,0,8,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step399836 : Forces 13 101 14 [3,1,0,7,12,9,6,5,13,0,8,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c528c3c718830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step399837 : Forces 13 101 14 [3,1,0,7,12,9,6,5,0,13,8,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step341293 : Forces 13 101 13 [3,1,0,7,12,9,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step399834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399836⟩, step399837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399838 : Forces 13 101 14 [3,1,0,7,0,9,6,5,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399839 : Forces 13 101 14 [3,1,13,7,0,9,6,5,12,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step399840 : Forces 13 101 14 [3,1,0,7,13,9,6,5,12,0,8,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step399841 : Forces 13 101 14 [3,1,0,7,0,9,6,5,12,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step341294 : Forces 13 101 13 [3,1,0,7,0,9,6,5,12,0,8,2] [] Required := by
  refine splitGap ?_ step399838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399839⟩, True.intro⟩, step399840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341295 : Forces 13 101 13 [3,1,0,7,0,9,6,5,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step245318 : Forces 13 101 12 [3,1,0,7,0,9,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step341291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341292⟩, True.intro⟩, step341293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341294⟩, step341295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160680 : Forces 13 101 11 [3,1,0,7,0,9,6,5,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step245318
  decide +kernel

theorem step95981 : Forces 13 101 10 [3,1,0,7,0,9,6,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160680
  decide +kernel

theorem step95982 : Forces 13 101 10 [3,1,0,7,0,0,6,5,9,0,8,2] [] Required := by
  refine priced 99 [(8,p 0x19314918a40a51c9a239482c518828c2),(1,p 0xc98a48a5209a239482c518828c2),(3,p 0x64a52489a294824418820c2),(6,p 0x318c)] ?_
  decide +kernel

theorem step341296 : Forces 13 101 13 [3,1,0,7,0,0,6,5,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step341297 : Forces 13 101 13 [3,1,12,7,0,0,6,5,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step341298 : Forces 13 101 13 [3,1,0,7,12,0,6,5,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step399842 : Forces 13 101 14 [3,1,0,7,0,12,6,5,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399843 : Forces 13 101 14 [3,1,13,7,0,12,6,5,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step430531 : Forces 13 101 15 [3,1,0,7,13,12,6,5,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430532 : Forces 13 101 15 [3,1,14,7,13,12,6,5,0,9,8,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step430533 : Forces 13 101 15 [3,1,0,7,13,12,6,5,14,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step399844 : Forces 13 101 14 [3,1,0,7,13,12,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step430531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399845 : Forces 13 101 14 [3,1,0,7,0,12,6,5,13,9,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step341299 : Forces 13 101 13 [3,1,0,7,0,12,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step399842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399843⟩, True.intro⟩, step399844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341300 : Forces 13 101 13 [3,1,0,7,0,0,6,5,12,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step245319 : Forces 13 101 12 [3,1,0,7,0,0,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step341296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341297⟩, True.intro⟩, step341298⟩, step341299⟩, True.intro⟩, True.intro⟩, step341300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160681 : Forces 13 101 11 [3,1,0,7,0,0,6,5,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step245319
  decide +kernel

theorem step95983 : Forces 13 101 10 [3,1,0,7,0,0,6,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step160681
  decide +kernel

theorem step46778 : Forces 13 101 9 [3,1,0,7,0,0,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step95978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95979⟩, True.intro⟩, step95980⟩, step95981⟩, True.intro⟩, True.intro⟩, step95982⟩, step95983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20429 : Forces 13 101 8 [3,1,0,7,0,0,6,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step46772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46773⟩, True.intro⟩, step46774⟩, step46775⟩, True.intro⟩, True.intro⟩, step46776⟩, step46777⟩, step46778⟩, True.intro⟩
  decide +kernel

theorem step46779 : Forces 13 101 9 [3,1,0,0,7,0,6,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step46780 : Forces 13 101 9 [3,1,8,0,7,0,6,5,0,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65964a4a0524e44831468a41852082902),(1,p 0x65954a4a04a4e44831458a41852082102),(3,p 0x195494a4318c)] ?_
  decide +kernel

theorem step46781 : Forces 13 101 9 [3,1,0,8,7,0,6,5,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0x65964c4a05a4e4c831441882c518828c2),(222,p 0x65964b4a0524e44831441882c518828c2),(445,p 0x65964a4a0524e44831441882c518828c2),(222,p 0x65964a4a0524e44831439882c518828c2),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step46782 : Forces 13 101 9 [3,1,0,0,7,8,6,5,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step46783 : Forces 13 101 9 [3,1,0,0,7,0,6,5,8,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step95984 : Forces 13 101 10 [3,1,0,0,7,0,6,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step95985 : Forces 13 101 10 [3,1,9,0,7,0,6,5,0,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x3262d454a4a04a4e44831458a41852082102),(3,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step95986 : Forces 13 101 10 [3,1,0,9,7,0,6,5,0,8,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step95987 : Forces 13 101 10 [3,1,0,0,7,9,6,5,0,8,0,2] [] Required := by
  refine priced 10006 [(417,p 0x3262d464c4a0624e292612929134618830c2),(139,p 0x19316a326250292712931134618830c2),(1111,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step95988 : Forces 13 101 10 [3,1,0,0,7,0,6,5,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step95989 : Forces 13 101 10 [3,1,0,0,7,0,6,5,0,8,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step46784 : Forces 13 101 9 [3,1,0,0,7,0,6,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step95984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95985⟩, step95986⟩, True.intro⟩, step95987⟩, True.intro⟩, True.intro⟩, step95988⟩, True.intro⟩, step95989⟩, True.intro⟩
  decide +kernel

theorem step95990 : Forces 13 101 10 [3,1,0,0,7,0,6,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step95991 : Forces 13 101 10 [3,1,9,0,7,0,6,5,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step341301 : Forces 13 101 13 [3,1,0,9,7,0,6,5,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step341302 : Forces 13 101 13 [3,1,12,9,7,0,6,5,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step341303 : Forces 13 101 13 [3,1,0,9,7,12,6,5,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x32c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step341304 : Forces 13 101 13 [3,1,0,9,7,0,6,5,12,0,8,2] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520528e4c831441882c518828c2),(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step399846 : Forces 13 101 14 [3,1,0,9,7,0,6,5,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399847 : Forces 13 101 14 [3,1,13,9,7,0,6,5,0,12,8,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step399848 : Forces 13 101 14 [3,1,0,9,7,13,6,5,0,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step399849 : Forces 13 101 14 [3,1,0,9,7,0,6,5,13,12,8,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step341305 : Forces 13 101 13 [3,1,0,9,7,0,6,5,0,12,8,2] [] Required := by
  refine splitGap ?_ step399846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399847⟩, True.intro⟩, True.intro⟩, step399848⟩, True.intro⟩, True.intro⟩, step399849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245320 : Forces 13 101 12 [3,1,0,9,7,0,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step341301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341302⟩, True.intro⟩, True.intro⟩, step341303⟩, True.intro⟩, True.intro⟩, step341304⟩, step341305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160682 : Forces 13 101 11 [3,1,0,9,7,0,6,5,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step245320
  decide +kernel

theorem step95992 : Forces 13 101 10 [3,1,0,9,7,0,6,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160682
  decide +kernel

theorem step95993 : Forces 13 101 10 [3,1,0,0,7,9,6,5,0,0,8,2] [] Required := by
  refine priced 10002 [(244,p 0x1964c4a0624e312614929344818838c2),(244,p 0x1964c4a0524e25261292912c518828c2),(1219,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step95994 : Forces 13 101 10 [3,1,0,0,7,0,6,5,9,0,8,2] [] Required := by
  refine priced 20 [(2,p 0x19314918a40a51c992628f2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step341306 : Forces 13 101 13 [3,1,0,0,7,0,6,5,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step430534 : Forces 13 101 15 [3,1,12,0,7,0,6,5,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step443761 : Forces 13 101 16 [3,1,12,14,7,0,6,5,0,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step443762 : Forces 13 101 16 [3,1,12,14,7,15,6,5,0,9,8,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step443763 : Forces 13 101 16 [3,1,12,14,7,0,6,5,15,9,8,2] [] Required := by
  refine collision 1 5 8 12 34 ?_
  decide +kernel

theorem step430535 : Forces 13 101 15 [3,1,12,14,7,0,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step443761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443762⟩, True.intro⟩, True.intro⟩, step443763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443764 : Forces 13 101 16 [3,1,12,0,7,14,6,5,0,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step443765 : Forces 13 101 16 [3,1,12,15,7,14,6,5,0,9,8,2] [] Required := by
  refine collision 2 4 4 7 27 ?_
  decide +kernel

theorem step443766 : Forces 13 101 16 [3,1,12,0,7,14,6,5,15,9,8,2] [] Required := by
  refine collision 4 8 8 11 32 ?_
  decide +kernel

theorem step430536 : Forces 13 101 15 [3,1,12,0,7,14,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step443764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430537 : Forces 13 101 15 [3,1,12,0,7,0,6,5,14,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step399850 : Forces 13 101 14 [3,1,12,0,7,0,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step430534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430535⟩, True.intro⟩, step430536⟩, True.intro⟩, True.intro⟩, step430537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341307 : Forces 13 101 13 [3,1,12,0,7,0,6,5,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step399850
  decide +kernel

theorem step341308 : Forces 13 101 13 [3,1,0,12,7,0,6,5,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step341309 : Forces 13 101 13 [3,1,0,0,7,12,6,5,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step341310 : Forces 13 101 13 [3,1,0,0,7,0,6,5,12,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step245321 : Forces 13 101 12 [3,1,0,0,7,0,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step341306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341307⟩, step341308⟩, True.intro⟩, step341309⟩, True.intro⟩, True.intro⟩, step341310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160683 : Forces 13 101 11 [3,1,0,0,7,0,6,5,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step245321
  decide +kernel

theorem step95995 : Forces 13 101 10 [3,1,0,0,7,0,6,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step160683
  decide +kernel

theorem step46785 : Forces 13 101 9 [3,1,0,0,7,0,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step95990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95991⟩, step95992⟩, True.intro⟩, step95993⟩, True.intro⟩, True.intro⟩, step95994⟩, step95995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20430 : Forces 13 101 8 [3,1,0,0,7,0,6,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step46779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46780⟩, step46781⟩, True.intro⟩, step46782⟩, True.intro⟩, True.intro⟩, step46783⟩, step46784⟩, step46785⟩, True.intro⟩
  decide +kernel

theorem step46786 : Forces 13 101 9 [3,1,0,0,0,7,6,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step46787 : Forces 13 101 9 [3,1,8,0,0,7,6,5,0,0,0,2] [] Required := by
  refine priced 9998 [(46,p 0x65964c4a0624e31262a89041882084102),(463,p 0x65954a4a04a4e25261e58841842082102),(834,p 0x32caa4a5025271e58841842082102),(463,p 0x19655252812938f24420c2104),(1203,p 0x65525291a2108)] ?_
  decide +kernel

theorem step95996 : Forces 13 101 10 [3,1,0,8,0,7,6,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step95997 : Forces 13 101 10 [3,1,9,8,0,7,6,5,0,0,0,2] [] Required := by
  refine collision 1 4 5 8 18 ?_
  decide +kernel

theorem step95998 : Forces 13 101 10 [3,1,0,8,9,7,6,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c2c518828c2),(1,p 0x6596494a04a4e24418820c2),(1,p 0x32ca64a501c318818c2)] ?_
  decide +kernel

theorem step95999 : Forces 13 101 10 [3,1,0,8,0,7,6,5,9,0,0,2] [] Required := by
  refine priced 9996 [(103,p 0x32c98a48c520628e31462a494844818838c2),(35,p 0x32c98a48c520628e2d4626494844818838c2),(103,p 0x32c98a48c520628e2d4626494834618830c2),(1069,p 0x65931491e314824418820c2)] ?_
  decide +kernel

theorem step96000 : Forces 13 101 10 [3,1,0,8,0,7,6,5,0,9,0,2] [] Required := by
  refine priced 9996 [(333,p 0x3262d464c4a0624e292626414834618830c2),(1000,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step96001 : Forces 13 101 10 [3,1,0,8,0,7,6,5,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step46788 : Forces 13 101 9 [3,1,0,8,0,7,6,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step95996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95997⟩, True.intro⟩, step95998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95999⟩, step96000⟩, step96001⟩, True.intro⟩
  decide +kernel

theorem step46789 : Forces 13 101 9 [3,1,0,0,8,7,6,5,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step46790 : Forces 13 101 9 [3,1,0,0,0,7,6,5,8,0,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step96002 : Forces 13 101 10 [3,1,0,0,0,7,6,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step96003 : Forces 13 101 10 [3,1,9,0,0,7,6,5,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step160684 : Forces 13 101 11 [3,1,0,9,0,7,6,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160685 : Forces 13 101 11 [3,1,10,9,0,7,6,5,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step160686 : Forces 13 101 11 [3,1,0,9,10,7,6,5,0,8,0,2] [] Required := by
  refine priced 15 [(1,p 0xc98b519312818938a4984a4a3c718838c2)] ?_
  decide +kernel

theorem step160687 : Forces 13 101 11 [3,1,0,9,0,7,6,5,10,8,0,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step160688 : Forces 13 101 11 [3,1,0,9,0,7,6,5,0,8,10,2] [] Required := by
  refine collision 5 8 9 11 18 ?_
  decide +kernel

theorem step96004 : Forces 13 101 10 [3,1,0,9,0,7,6,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step160684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160685⟩, True.intro⟩, step160686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160687⟩, True.intro⟩, step160688⟩, True.intro⟩
  decide +kernel

theorem step96005 : Forces 13 101 10 [3,1,0,0,9,7,6,5,0,8,0,2] [] Required := by
  refine priced 10006 [(417,p 0x3262d464c4a0624e292612929134618830c2),(139,p 0x19316a326250292712931134618830c2),(1111,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step96006 : Forces 13 101 10 [3,1,0,0,0,7,6,5,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step96007 : Forces 13 101 10 [3,1,0,0,0,7,6,5,0,8,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step46791 : Forces 13 101 9 [3,1,0,0,0,7,6,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step96002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96003⟩, step96004⟩, step96005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96006⟩, True.intro⟩, step96007⟩, True.intro⟩
  decide +kernel

theorem step96008 : Forces 13 101 10 [3,1,0,0,0,7,6,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step96009 : Forces 13 101 10 [3,1,9,0,0,7,6,5,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step341311 : Forces 13 101 13 [3,1,0,9,0,7,6,5,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step341312 : Forces 13 101 13 [3,1,12,9,0,7,6,5,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step341313 : Forces 13 101 13 [3,1,0,9,12,7,6,5,0,0,8,2] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a483c718838c2),(625,p 0x195494a04a4e24418820c2)] ?_
  decide +kernel

theorem step341314 : Forces 13 101 13 [3,1,0,9,0,7,6,5,12,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x325a92294822314824418820c2)] ?_
  decide +kernel

theorem step430538 : Forces 13 101 15 [3,1,0,9,0,7,6,5,0,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step430539 : Forces 13 101 15 [3,1,14,9,0,7,6,5,0,12,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step443767 : Forces 13 101 16 [3,1,0,9,14,7,6,5,0,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443768 : Forces 13 101 16 [3,1,15,9,14,7,6,5,0,12,8,2] [] Required := by
  refine priced 2 [(1,p 0x264a50)] ?_
  decide +kernel

theorem step443769 : Forces 13 101 16 [3,1,0,9,14,7,6,5,15,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step430540 : Forces 13 101 15 [3,1,0,9,14,7,6,5,0,12,8,2] [] Required := by
  refine splitGap ?_ step443767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443770 : Forces 13 101 16 [3,1,0,9,0,7,6,5,14,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step443771 : Forces 13 101 16 [3,1,15,9,0,7,6,5,14,12,8,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step443772 : Forces 13 101 16 [3,1,0,9,15,7,6,5,14,12,8,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step430541 : Forces 13 101 15 [3,1,0,9,0,7,6,5,14,12,8,2] [] Required := by
  refine splitGap ?_ step443770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443771⟩, True.intro⟩, step443772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399851 : Forces 13 101 14 [3,1,0,9,0,7,6,5,0,12,8,2] [] Required := by
  refine splitGap ?_ step430538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430539⟩, True.intro⟩, step430540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341315 : Forces 13 101 13 [3,1,0,9,0,7,6,5,0,12,8,2] [] Required := by
  refine advance 5 7 ?_ step399851
  decide +kernel

theorem step245322 : Forces 13 101 12 [3,1,0,9,0,7,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step341311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341312⟩, True.intro⟩, step341313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341314⟩, step341315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160689 : Forces 13 101 11 [3,1,0,9,0,7,6,5,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step245322
  decide +kernel

theorem step96010 : Forces 13 101 10 [3,1,0,9,0,7,6,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160689
  decide +kernel

theorem step96011 : Forces 13 101 10 [3,1,0,0,9,7,6,5,0,0,8,2] [] Required := by
  refine priced 10002 [(244,p 0x1964c4a0624e312614929344818838c2),(244,p 0x1964c4a0524e25261292912c518828c2),(1219,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step96012 : Forces 13 101 10 [3,1,0,0,0,7,6,5,9,0,8,2] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40c51c5a8c4d134618830c2),(889,p 0x64c524529044d24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step96013 : Forces 13 101 10 [3,1,0,0,0,7,6,5,0,9,8,2] [] Required := by
  refine priced 9999 [(833,p 0xc94940a49c4a4c44f24418820c2),(417,p 0x2a4a503cb1c318818c2),(1250,p 0x4a523491c318818c2),(2083,p 0x2108)] ?_
  decide +kernel

theorem step46792 : Forces 13 101 9 [3,1,0,0,0,7,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step96008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96009⟩, step96010⟩, step96011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96012⟩, step96013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20431 : Forces 13 101 8 [3,1,0,0,0,7,6,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step46786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46787⟩, step46788⟩, step46789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46790⟩, step46791⟩, step46792⟩, True.intro⟩
  decide +kernel

theorem step20432 : Forces 13 101 8 [3,1,0,0,0,0,6,5,7,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0xcb26292314816a3934d12c518828c2),(277,p 0xcb26292314816a39344d2c518828c2),(834,p 0xc94a50f2c91c318818c2),(555,p 0xb5ac2108)] ?_
  decide +kernel

end Pure13L101
