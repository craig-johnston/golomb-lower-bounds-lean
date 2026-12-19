import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46674 : Forces 13 101 9 [3,1,0,6,0,0,7,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step46675 : Forces 13 101 9 [3,1,8,6,0,0,7,5,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step46676 : Forces 13 101 9 [3,1,0,6,8,0,7,5,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0x65964c4a05a4e4c831441882c518828c2),(222,p 0x65964b4a0524e44831441882c518828c2),(445,p 0x65964a4a0524e44831441882c518828c2),(222,p 0x65964a4a0524e44831439882c518828c2),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step95781 : Forces 13 101 10 [3,1,0,6,0,8,7,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step95782 : Forces 13 101 10 [3,1,9,6,0,8,7,5,0,0,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step95783 : Forces 13 101 10 [3,1,0,6,9,8,7,5,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step95784 : Forces 13 101 10 [3,1,0,6,0,8,7,5,9,0,0,2] [] Required := by
  refine priced 10003 [(455,p 0x1964c524629029472241482c518828c2),(227,p 0xcb2629229481e39482c518820c2),(227,p 0xcb2629229481e394824418820c2),(455,p 0x6592d491a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step95785 : Forces 13 101 10 [3,1,0,6,0,8,7,5,0,9,0,2] [] Required := by
  refine priced 10002 [(476,p 0x3262d464c4a0524e25262241482c518828c2),(953,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step160425 : Forces 13 101 11 [3,1,0,6,0,8,7,5,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step160426 : Forces 13 101 11 [3,1,10,6,0,8,7,5,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160427 : Forces 13 101 11 [3,1,0,6,10,8,7,5,0,0,9,2] [] Required := by
  refine priced 10000 [(333,p 0x32c98940a49c4a4c34618830c2),(334,p 0x32c98940949c4a4c2c518828c2),(333,p 0x32c96940949c4a4c2c518828c2),(1000,p 0x5294)] ?_
  decide +kernel

theorem step160428 : Forces 13 101 11 [3,1,0,6,0,8,7,5,10,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step399771 : Forces 13 101 14 [3,1,0,6,0,8,7,5,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399772 : Forces 13 101 14 [3,1,13,6,0,8,7,5,0,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step399773 : Forces 13 101 14 [3,1,0,6,13,8,7,5,0,10,9,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step399774 : Forces 13 101 14 [3,1,0,6,0,8,7,5,13,10,9,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step341014 : Forces 13 101 13 [3,1,0,6,0,8,7,5,0,10,9,2] [] Required := by
  refine splitGap ?_ step399771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399772⟩, True.intro⟩, step399773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244981 : Forces 13 101 12 [3,1,0,6,0,8,7,5,0,10,9,2] [] Required := by
  refine advance 6 8 ?_ step341014
  decide +kernel

theorem step160429 : Forces 13 101 11 [3,1,0,6,0,8,7,5,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step244981
  decide +kernel

theorem step95786 : Forces 13 101 10 [3,1,0,6,0,8,7,5,0,0,9,2] [] Required := by
  refine splitGap ?_ step160425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160426⟩, True.intro⟩, step160427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160428⟩, step160429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46677 : Forces 13 101 9 [3,1,0,6,0,8,7,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step95781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95782⟩, True.intro⟩, step95783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95784⟩, step95785⟩, step95786⟩, True.intro⟩
  decide +kernel

theorem step46678 : Forces 13 101 9 [3,1,0,6,0,0,7,5,8,0,0,2] [] Required := by
  refine priced 10000 [(758,p 0x659314918a40a51c9a239482c518828c2),(151,p 0x659314914a40a51c9a239482c518828c2),(303,p 0x1964a52489a294824418820c2),(606,p 0xb5ac318c)] ?_
  decide +kernel

theorem step95787 : Forces 13 101 10 [3,1,0,6,0,0,7,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step95788 : Forces 13 101 10 [3,1,9,6,0,0,7,5,0,8,0,2] [] Required := by
  refine priced 10001 [(411,p 0x3262d464c4a0524e4d118a40c51852882942),(222,p 0x3262d464c4a04a4e4d118a40c51852882942),(126,p 0x3262d464b4a04a4e45118a40a51852882942),(159,p 0x3262d45ca4a04a4e45114a40a51852882942),(601,p 0xc98b513252822314a),(32,p 0xc98b51325281a294a),(31,p 0x62d625291a294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step95789 : Forces 13 101 10 [3,1,0,6,9,0,7,5,0,8,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step160430 : Forces 13 101 11 [3,1,0,6,0,9,7,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160431 : Forces 13 101 11 [3,1,10,6,0,9,7,5,0,8,0,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step160432 : Forces 13 101 11 [3,1,0,6,10,9,7,5,0,8,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step160433 : Forces 13 101 11 [3,1,0,6,0,9,7,5,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step160434 : Forces 13 101 11 [3,1,0,6,0,9,7,5,0,8,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step95790 : Forces 13 101 10 [3,1,0,6,0,9,7,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step160430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160431⟩, True.intro⟩, step160432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160433⟩, True.intro⟩, step160434⟩, True.intro⟩
  decide +kernel

theorem step95791 : Forces 13 101 10 [3,1,0,6,0,0,7,5,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step160435 : Forces 13 101 11 [3,1,0,6,0,0,7,5,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step160436 : Forces 13 101 11 [3,1,10,6,0,0,7,5,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step399775 : Forces 13 101 14 [3,1,0,6,10,0,7,5,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399776 : Forces 13 101 14 [3,1,13,6,10,0,7,5,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step430493 : Forces 13 101 15 [3,1,0,6,10,13,7,5,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430494 : Forces 13 101 15 [3,1,14,6,10,13,7,5,0,8,9,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step430495 : Forces 13 101 15 [3,1,0,6,10,13,7,5,14,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step399777 : Forces 13 101 14 [3,1,0,6,10,13,7,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step430493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399778 : Forces 13 101 14 [3,1,0,6,10,0,7,5,13,8,9,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step341015 : Forces 13 101 13 [3,1,0,6,10,0,7,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step399775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399776⟩, True.intro⟩, True.intro⟩, step399777⟩, True.intro⟩, True.intro⟩, step399778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244982 : Forces 13 101 12 [3,1,0,6,10,0,7,5,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step341015
  decide +kernel

theorem step160437 : Forces 13 101 11 [3,1,0,6,10,0,7,5,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step244982
  decide +kernel

theorem step160438 : Forces 13 101 11 [3,1,0,6,0,10,7,5,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step160439 : Forces 13 101 11 [3,1,0,6,0,0,7,5,10,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step95792 : Forces 13 101 10 [3,1,0,6,0,0,7,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step160435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160436⟩, True.intro⟩, step160437⟩, step160438⟩, True.intro⟩, True.intro⟩, step160439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46679 : Forces 13 101 9 [3,1,0,6,0,0,7,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step95787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95788⟩, True.intro⟩, step95789⟩, step95790⟩, True.intro⟩, True.intro⟩, step95791⟩, True.intro⟩, step95792⟩, True.intro⟩
  decide +kernel

theorem step95793 : Forces 13 101 10 [3,1,0,6,0,0,7,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step95794 : Forces 13 101 10 [3,1,9,6,0,0,7,5,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step244983 : Forces 13 101 12 [3,1,0,6,9,0,7,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step244984 : Forces 13 101 12 [3,1,11,6,9,0,7,5,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step244985 : Forces 13 101 12 [3,1,0,6,9,11,7,5,0,0,8,2] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c4a4c2c518828c2),(278,p 0x195ca4a04a4e2c518828c2),(833,p 0x5294)] ?_
  decide +kernel

theorem step244986 : Forces 13 101 12 [3,1,0,6,9,0,7,5,11,0,8,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step399779 : Forces 13 101 14 [3,1,0,6,9,0,7,5,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399780 : Forces 13 101 14 [3,1,13,6,9,0,7,5,0,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step430496 : Forces 13 101 15 [3,1,0,6,9,13,7,5,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430497 : Forces 13 101 15 [3,1,14,6,9,13,7,5,0,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step430498 : Forces 13 101 15 [3,1,0,6,9,13,7,5,14,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step399781 : Forces 13 101 14 [3,1,0,6,9,13,7,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step430496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399782 : Forces 13 101 14 [3,1,0,6,9,0,7,5,13,11,8,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step341016 : Forces 13 101 13 [3,1,0,6,9,0,7,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step399779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399780⟩, True.intro⟩, True.intro⟩, step399781⟩, True.intro⟩, True.intro⟩, step399782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244987 : Forces 13 101 12 [3,1,0,6,9,0,7,5,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step341016
  decide +kernel

theorem step160440 : Forces 13 101 11 [3,1,0,6,9,0,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step244983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244984⟩, True.intro⟩, True.intro⟩, step244985⟩, True.intro⟩, True.intro⟩, step244986⟩, step244987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95795 : Forces 13 101 10 [3,1,0,6,9,0,7,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160440
  decide +kernel

theorem step244988 : Forces 13 101 12 [3,1,0,6,0,9,7,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step244989 : Forces 13 101 12 [3,1,11,6,0,9,7,5,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step244990 : Forces 13 101 12 [3,1,0,6,11,9,7,5,0,0,8,2] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c4a4c2c518828c2),(278,p 0x195ca4a04a4e2c518828c2),(833,p 0x5294)] ?_
  decide +kernel

theorem step244991 : Forces 13 101 12 [3,1,0,6,0,9,7,5,11,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step244992 : Forces 13 101 12 [3,1,0,6,0,9,7,5,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step160441 : Forces 13 101 11 [3,1,0,6,0,9,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step244988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244989⟩, True.intro⟩, step244990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244991⟩, step244992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95796 : Forces 13 101 10 [3,1,0,6,0,9,7,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160441
  decide +kernel

theorem step95797 : Forces 13 101 10 [3,1,0,6,0,0,7,5,9,0,8,2] [] Required := by
  refine priced 99 [(8,p 0x19314918a40a51c9a239482c518828c2),(1,p 0xc98a48a5209a239482c518828c2),(3,p 0x64a52489a294824418820c2),(6,p 0x318c)] ?_
  decide +kernel

theorem step244993 : Forces 13 101 12 [3,1,0,6,0,0,7,5,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step244994 : Forces 13 101 12 [3,1,11,6,0,0,7,5,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step244995 : Forces 13 101 12 [3,1,0,6,11,0,7,5,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step399783 : Forces 13 101 14 [3,1,0,6,0,11,7,5,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399784 : Forces 13 101 14 [3,1,13,6,0,11,7,5,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step399785 : Forces 13 101 14 [3,1,0,6,13,11,7,5,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step399786 : Forces 13 101 14 [3,1,0,6,0,11,7,5,13,9,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step341017 : Forces 13 101 13 [3,1,0,6,0,11,7,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step399783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399784⟩, True.intro⟩, step399785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244996 : Forces 13 101 12 [3,1,0,6,0,11,7,5,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step341017
  decide +kernel

theorem step244997 : Forces 13 101 12 [3,1,0,6,0,0,7,5,11,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160442 : Forces 13 101 11 [3,1,0,6,0,0,7,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step244993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244994⟩, True.intro⟩, step244995⟩, step244996⟩, True.intro⟩, True.intro⟩, step244997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95798 : Forces 13 101 10 [3,1,0,6,0,0,7,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step160442
  decide +kernel

theorem step46680 : Forces 13 101 9 [3,1,0,6,0,0,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step95793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95794⟩, True.intro⟩, step95795⟩, step95796⟩, True.intro⟩, True.intro⟩, step95797⟩, step95798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20407 : Forces 13 101 8 [3,1,0,6,0,0,7,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step46674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46675⟩, True.intro⟩, step46676⟩, step46677⟩, True.intro⟩, True.intro⟩, step46678⟩, step46679⟩, step46680⟩, True.intro⟩
  decide +kernel

theorem step46681 : Forces 13 101 9 [3,1,0,6,0,0,0,5,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262923148269a239482c518828c2),(1,p 0x65931492689e314824418820c2),(1,p 0x19314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step46682 : Forces 13 101 9 [3,1,8,6,0,0,0,5,7,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step46683 : Forces 13 101 9 [3,1,0,6,8,0,0,5,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step46684 : Forces 13 101 9 [3,1,0,6,0,8,0,5,7,0,0,2] [] Required := by
  refine priced 10000 [(133,p 0x659314918a41524e622394834618830c2),(667,p 0x659314918a41524e62239482c518828c2),(400,p 0x659294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step46685 : Forces 13 101 9 [3,1,0,6,0,0,8,5,7,0,0,2] [] Required := by
  refine priced 10000 [(758,p 0x659314918a40a51c9a239482c518828c2),(151,p 0x659314914a40a51c9a239482c518828c2),(303,p 0x1964a52489a294824418820c2),(606,p 0xb5ac318c)] ?_
  decide +kernel

theorem step46686 : Forces 13 101 9 [3,1,0,6,0,0,0,5,7,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d23168269a239482c518828c2),(666,p 0x3262d431692689e314824418820c2)] ?_
  decide +kernel

theorem step95799 : Forces 13 101 10 [3,1,0,6,0,0,0,5,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step95800 : Forces 13 101 10 [3,1,9,6,0,0,0,5,7,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95801 : Forces 13 101 10 [3,1,0,6,9,0,0,5,7,0,8,2] [] Required := by
  refine priced 10001 [(571,p 0x19314918a4134c831439882c518828c2),(286,p 0x19314918a4134c731431882c518828c2),(286,p 0x19314916a4134c731431882c518820c2),(857,p 0x1e318c)] ?_
  decide +kernel

theorem step244998 : Forces 13 101 12 [3,1,0,6,0,9,0,5,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step244999 : Forces 13 101 12 [3,1,11,6,0,9,0,5,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step245000 : Forces 13 101 12 [3,1,0,6,11,9,0,5,7,0,8,2] [] Required := by
  refine priced 10003 [(256,p 0xc98a48c520a94730939441c834618830c2),(257,p 0xc98a48c520a92730839439c834618828c2),(513,p 0x64c52462904c939841ca2c518820c2)] ?_
  decide +kernel

theorem step399787 : Forces 13 101 14 [3,1,0,6,0,9,11,5,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399788 : Forces 13 101 14 [3,1,13,6,0,9,11,5,7,0,8,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step399789 : Forces 13 101 14 [3,1,0,6,13,9,11,5,7,0,8,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c528c3c718830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step399790 : Forces 13 101 14 [3,1,0,6,0,9,11,5,7,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step341018 : Forces 13 101 13 [3,1,0,6,0,9,11,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step399787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399788⟩, True.intro⟩, step399789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245001 : Forces 13 101 12 [3,1,0,6,0,9,11,5,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step341018
  decide +kernel

theorem step245002 : Forces 13 101 12 [3,1,0,6,0,9,0,5,7,11,8,2] [] Required := by
  refine priced 17 [(1,p 0x1524e62239482c518828c2),(1,p 0x1324e61e31482c518820c2)] ?_
  decide +kernel

theorem step160443 : Forces 13 101 11 [3,1,0,6,0,9,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step244998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244999⟩, True.intro⟩, step245000⟩, True.intro⟩, step245001⟩, True.intro⟩, True.intro⟩, step245002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95802 : Forces 13 101 10 [3,1,0,6,0,9,0,5,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160443
  decide +kernel

theorem step95803 : Forces 13 101 10 [3,1,0,6,0,0,9,5,7,0,8,2] [] Required := by
  refine priced 99 [(8,p 0x19314918a40a51c9a239482c518828c2),(1,p 0xc98a48a5209a239482c518828c2),(3,p 0x64a52489a294824418820c2),(6,p 0x318c)] ?_
  decide +kernel

theorem step95804 : Forces 13 101 10 [3,1,0,6,0,0,0,5,7,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step46687 : Forces 13 101 9 [3,1,0,6,0,0,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step95799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95800⟩, True.intro⟩, step95801⟩, step95802⟩, step95803⟩, True.intro⟩, True.intro⟩, step95804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20408 : Forces 13 101 8 [3,1,0,6,0,0,0,5,7,0,0,2] [] Required := by
  refine splitGap ?_ step46681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46682⟩, True.intro⟩, step46683⟩, step46684⟩, step46685⟩, True.intro⟩, True.intro⟩, step46686⟩, step46687⟩, True.intro⟩
  decide +kernel

theorem step46688 : Forces 13 101 9 [3,1,0,6,0,0,0,5,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step46689 : Forces 13 101 9 [3,1,8,6,0,0,0,5,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c98941755320a41051862883142),(104,p 0x64c5a8c9894175531ca40e51862883142),(48,p 0x64c5a8c9894175511ca40e51862883142),(19,p 0x64c5a8c9894174511ca40e51852882942),(200,p 0x64c5a8c98941745118a40c51852882942),(200,p 0x64c5a8c98941545118a40c51852882942),(19,p 0x64c5a8c96941545118a40c51852882942),(19,p 0x64c5a8c96941144f18a40a51852882942),(57,p 0x19316a325a504513c52902946),(38,p 0x19316a3252504513c52902946),(19,p 0x19316a2a52504513452902946),(915,p 0xc98b50a4a489e314a)] ?_
  decide +kernel

theorem step46690 : Forces 13 101 9 [3,1,0,6,8,0,0,5,0,7,0,2] [] Required := by
  refine priced 9997 [(476,p 0x64c5a8c9894154c8314418834618830c2),(476,p 0x64c5a8c98941544831439882c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step95805 : Forces 13 101 10 [3,1,0,6,0,8,0,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step95806 : Forces 13 101 10 [3,1,9,6,0,8,0,5,0,7,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step95807 : Forces 13 101 10 [3,1,0,6,9,8,0,5,0,7,0,2] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step160444 : Forces 13 101 11 [3,1,0,6,0,8,9,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160445 : Forces 13 101 11 [3,1,10,6,0,8,9,5,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step160446 : Forces 13 101 11 [3,1,0,6,10,8,9,5,0,7,0,2] [] Required := by
  refine priced 15 [(1,p 0xc98b519312818938a4984a4a3c718838c2)] ?_
  decide +kernel

theorem step160447 : Forces 13 101 11 [3,1,0,6,0,8,9,5,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step160448 : Forces 13 101 11 [3,1,0,6,0,8,9,5,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step95808 : Forces 13 101 10 [3,1,0,6,0,8,9,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step160444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160445⟩, True.intro⟩, step160446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160447⟩, True.intro⟩, step160448⟩, True.intro⟩
  decide +kernel

theorem step95809 : Forces 13 101 10 [3,1,0,6,0,8,0,5,9,7,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step160449 : Forces 13 101 11 [3,1,0,6,0,8,0,5,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step160450 : Forces 13 101 11 [3,1,10,6,0,8,0,5,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160451 : Forces 13 101 11 [3,1,0,6,10,8,0,5,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step160452 : Forces 13 101 11 [3,1,0,6,0,8,10,5,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step160453 : Forces 13 101 11 [3,1,0,6,0,8,0,5,10,7,9,2] [] Required := by
  refine priced 17 [(1,p 0x1524e622394834618828c2),(1,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step95810 : Forces 13 101 10 [3,1,0,6,0,8,0,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step160449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160450⟩, True.intro⟩, step160451⟩, True.intro⟩, step160452⟩, True.intro⟩, step160453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46691 : Forces 13 101 9 [3,1,0,6,0,8,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step95805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95806⟩, True.intro⟩, step95807⟩, True.intro⟩, step95808⟩, True.intro⟩, step95809⟩, True.intro⟩, step95810⟩, True.intro⟩
  decide +kernel

theorem step95811 : Forces 13 101 10 [3,1,0,6,0,0,8,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step95812 : Forces 13 101 10 [3,1,9,6,0,0,8,5,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step95813 : Forces 13 101 10 [3,1,0,6,9,0,8,5,0,7,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step160454 : Forces 13 101 11 [3,1,0,6,0,9,8,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160455 : Forces 13 101 11 [3,1,10,6,0,9,8,5,0,7,0,2] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step160456 : Forces 13 101 11 [3,1,0,6,10,9,8,5,0,7,0,2] [] Required := by
  refine priced 15 [(1,p 0xc98b519312818938a4984a4a3c718838c2)] ?_
  decide +kernel

theorem step160457 : Forces 13 101 11 [3,1,0,6,0,9,8,5,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step160458 : Forces 13 101 11 [3,1,0,6,0,9,8,5,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step95814 : Forces 13 101 10 [3,1,0,6,0,9,8,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step160454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160455⟩, True.intro⟩, step160456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160457⟩, True.intro⟩, step160458⟩, True.intro⟩
  decide +kernel

theorem step95815 : Forces 13 101 10 [3,1,0,6,0,0,8,5,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step160459 : Forces 13 101 11 [3,1,0,6,0,0,8,5,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step160460 : Forces 13 101 11 [3,1,10,6,0,0,8,5,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160461 : Forces 13 101 11 [3,1,0,6,10,0,8,5,0,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step160462 : Forces 13 101 11 [3,1,0,6,0,10,8,5,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step160463 : Forces 13 101 11 [3,1,0,6,0,0,8,5,10,7,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step95816 : Forces 13 101 10 [3,1,0,6,0,0,8,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step160459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160460⟩, True.intro⟩, step160461⟩, step160462⟩, True.intro⟩, True.intro⟩, step160463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46692 : Forces 13 101 9 [3,1,0,6,0,0,8,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step95811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95812⟩, True.intro⟩, step95813⟩, step95814⟩, True.intro⟩, True.intro⟩, step95815⟩, True.intro⟩, step95816⟩, True.intro⟩
  decide +kernel

theorem step46693 : Forces 13 101 9 [3,1,0,6,0,0,0,5,8,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d23168269a239482c518828c2),(666,p 0x3262d431692689e314824418820c2)] ?_
  decide +kernel

theorem step95817 : Forces 13 101 10 [3,1,0,6,0,0,0,5,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step95818 : Forces 13 101 10 [3,1,9,6,0,0,0,5,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95819 : Forces 13 101 10 [3,1,0,6,9,0,0,5,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step245003 : Forces 13 101 12 [3,1,0,6,0,9,0,5,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245004 : Forces 13 101 12 [3,1,11,6,0,9,0,5,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step245005 : Forces 13 101 12 [3,1,0,6,11,9,0,5,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step341019 : Forces 13 101 13 [3,1,0,6,0,9,11,5,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341020 : Forces 13 101 13 [3,1,12,6,0,9,11,5,0,7,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step399791 : Forces 13 101 14 [3,1,0,6,12,9,11,5,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step399792 : Forces 13 101 14 [3,1,13,6,12,9,11,5,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step399793 : Forces 13 101 14 [3,1,0,6,12,9,11,5,13,7,8,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step341021 : Forces 13 101 13 [3,1,0,6,12,9,11,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step399791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341022 : Forces 13 101 13 [3,1,0,6,0,9,11,5,12,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step245006 : Forces 13 101 12 [3,1,0,6,0,9,11,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step341019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341020⟩, True.intro⟩, step341021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245007 : Forces 13 101 12 [3,1,0,6,0,9,0,5,11,7,8,2] [] Required := by
  refine priced 17 [(1,p 0x1524e62239482c518828c2),(1,p 0x1324e61e31482c518820c2)] ?_
  decide +kernel

theorem step160464 : Forces 13 101 11 [3,1,0,6,0,9,0,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step245003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245004⟩, True.intro⟩, step245005⟩, True.intro⟩, step245006⟩, True.intro⟩, step245007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95820 : Forces 13 101 10 [3,1,0,6,0,9,0,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step160464
  decide +kernel

theorem step245008 : Forces 13 101 12 [3,1,0,6,0,0,9,5,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step245009 : Forces 13 101 12 [3,1,11,6,0,0,9,5,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step245010 : Forces 13 101 12 [3,1,0,6,11,0,9,5,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step341023 : Forces 13 101 13 [3,1,0,6,0,11,9,5,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341024 : Forces 13 101 13 [3,1,12,6,0,11,9,5,0,7,8,2] [] Required := by
  refine priced 16 [(1,p 0x3262503462902946),(4,p 0x4c94a0314a),(3,p 0x294a)] ?_
  decide +kernel

theorem step399794 : Forces 13 101 14 [3,1,0,6,12,11,9,5,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step399795 : Forces 13 101 14 [3,1,13,6,12,11,9,5,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step399796 : Forces 13 101 14 [3,1,0,6,12,11,9,5,13,7,8,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step341025 : Forces 13 101 13 [3,1,0,6,12,11,9,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step399794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341026 : Forces 13 101 13 [3,1,0,6,0,11,9,5,12,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step245011 : Forces 13 101 12 [3,1,0,6,0,11,9,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step341023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341024⟩, True.intro⟩, step341025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245012 : Forces 13 101 12 [3,1,0,6,0,0,9,5,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160465 : Forces 13 101 11 [3,1,0,6,0,0,9,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step245008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245009⟩, True.intro⟩, step245010⟩, step245011⟩, True.intro⟩, True.intro⟩, step245012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95821 : Forces 13 101 10 [3,1,0,6,0,0,9,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step160465
  decide +kernel

theorem step95822 : Forces 13 101 10 [3,1,0,6,0,0,0,5,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step46694 : Forces 13 101 9 [3,1,0,6,0,0,0,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step95817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95818⟩, True.intro⟩, step95819⟩, step95820⟩, step95821⟩, True.intro⟩, step95822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20409 : Forces 13 101 8 [3,1,0,6,0,0,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step46688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46689⟩, True.intro⟩, step46690⟩, step46691⟩, step46692⟩, True.intro⟩, step46693⟩, True.intro⟩, step46694⟩, True.intro⟩
  decide +kernel

end Pure13L101
