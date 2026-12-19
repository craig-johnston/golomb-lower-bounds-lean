import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25228 : Forces 13 101 9 [1,4,0,2,0,0,6,7,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step25229 : Forces 13 101 9 [1,4,8,2,0,0,6,7,0,0,0,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step25230 : Forces 13 101 9 [1,4,0,2,8,0,6,7,0,0,0,3] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0524e4c831441882c518828c2),(186,p 0x65964b4a0524e4c831441882c518828c2),(370,p 0x65964b4a04a4e4c831439882c518828c2),(185,p 0x6595494a04a4e44731431882c518828c2),(926,p 0x2e5294)] ?_
  decide +kernel

theorem step55854 : Forces 13 101 10 [1,4,0,2,0,8,6,7,0,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step55855 : Forces 13 101 10 [1,4,9,2,0,8,6,7,0,0,0,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step55856 : Forces 13 101 10 [1,4,0,2,9,8,6,7,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c2c518828c2),(1,p 0x6596494a04a4e24418820c2),(1,p 0x32ca64a501c318818c2)] ?_
  decide +kernel

theorem step55857 : Forces 13 101 10 [1,4,0,2,0,8,6,7,9,0,0,3] [] Required := by
  refine priced 10003 [(455,p 0x1964c524629029472241482c518828c2),(227,p 0xcb2629229481e39482c518820c2),(227,p 0xcb2629229481e394824418820c2),(455,p 0x6592d491a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step55858 : Forces 13 101 10 [1,4,0,2,0,8,6,7,0,9,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e292622414834518828c2),(1,p 0x19316a2a4a5025271a314824418820c2)] ?_
  decide +kernel

theorem step107714 : Forces 13 101 11 [1,4,0,2,0,8,6,7,0,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step107715 : Forces 13 101 11 [1,4,10,2,0,8,6,7,0,0,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107716 : Forces 13 101 11 [1,4,0,2,10,8,6,7,0,0,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step107717 : Forces 13 101 11 [1,4,0,2,0,8,6,7,10,0,9,3] [] Required := by
  refine priced 10005 [(159,p 0xc98a48c520628e29462649483c718838c2),(952,p 0x32629229481e394824418820c2),(318,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step173981 : Forces 13 101 12 [1,4,0,2,0,8,6,7,0,10,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step173982 : Forces 13 101 12 [1,4,11,2,0,8,6,7,0,10,9,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step173983 : Forces 13 101 12 [1,4,0,2,11,8,6,7,0,10,9,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step173984 : Forces 13 101 12 [1,4,0,2,0,8,6,7,11,10,9,3] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step107718 : Forces 13 101 11 [1,4,0,2,0,8,6,7,0,10,9,3] [] Required := by
  refine splitGap ?_ step173981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173982⟩, True.intro⟩, step173983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55859 : Forces 13 101 10 [1,4,0,2,0,8,6,7,0,0,9,3] [] Required := by
  refine splitGap ?_ step107714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107715⟩, True.intro⟩, step107716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107717⟩, step107718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25231 : Forces 13 101 9 [1,4,0,2,0,8,6,7,0,0,0,3] [] Required := by
  refine splitGap ?_ step55854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55855⟩, True.intro⟩, step55856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55857⟩, step55858⟩, step55859⟩, True.intro⟩
  decide +kernel

theorem step25232 : Forces 13 101 9 [1,4,0,2,0,0,6,7,8,0,0,3] [] Required := by
  refine priced 10002 [(698,p 0x659314916a40a51c9a241482c518828c2),(232,p 0x659314916a40a51c99e31482c418820c2),(117,p 0x32c94a48a52099a314824418820c2),(116,p 0x32c94a48a520896294824418820c2),(116,p 0x1964a524896294824418820c2)] ?_
  decide +kernel

theorem step55860 : Forces 13 101 10 [1,4,0,2,0,0,6,7,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step55861 : Forces 13 101 10 [1,4,9,2,0,0,6,7,0,8,0,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step55862 : Forces 13 101 10 [1,4,0,2,9,0,6,7,0,8,0,3] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step107719 : Forces 13 101 11 [1,4,0,2,0,9,6,7,0,8,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step107720 : Forces 13 101 11 [1,4,10,2,0,9,6,7,0,8,0,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step107721 : Forces 13 101 11 [1,4,0,2,10,9,6,7,0,8,0,3] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step107722 : Forces 13 101 11 [1,4,0,2,0,9,6,7,10,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step107723 : Forces 13 101 11 [1,4,0,2,0,9,6,7,0,8,10,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step55863 : Forces 13 101 10 [1,4,0,2,0,9,6,7,0,8,0,3] [] Required := by
  refine splitGap ?_ step107719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107720⟩, True.intro⟩, step107721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107722⟩, True.intro⟩, step107723⟩, True.intro⟩
  decide +kernel

theorem step55864 : Forces 13 101 10 [1,4,0,2,0,0,6,7,9,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step107724 : Forces 13 101 11 [1,4,0,2,0,0,6,7,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step107725 : Forces 13 101 11 [1,4,10,2,0,0,6,7,0,8,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107726 : Forces 13 101 11 [1,4,0,2,10,0,6,7,0,8,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step173985 : Forces 13 101 12 [1,4,0,2,0,10,6,7,0,8,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step173986 : Forces 13 101 12 [1,4,11,2,0,10,6,7,0,8,9,3] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step173987 : Forces 13 101 12 [1,4,0,2,11,10,6,7,0,8,9,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step173988 : Forces 13 101 12 [1,4,0,2,0,10,6,7,11,8,9,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step107727 : Forces 13 101 11 [1,4,0,2,0,10,6,7,0,8,9,3] [] Required := by
  refine splitGap ?_ step173985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173986⟩, True.intro⟩, step173987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107728 : Forces 13 101 11 [1,4,0,2,0,0,6,7,10,8,9,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step55865 : Forces 13 101 10 [1,4,0,2,0,0,6,7,0,8,9,3] [] Required := by
  refine splitGap ?_ step107724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107725⟩, True.intro⟩, step107726⟩, step107727⟩, True.intro⟩, True.intro⟩, step107728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25233 : Forces 13 101 9 [1,4,0,2,0,0,6,7,0,8,0,3] [] Required := by
  refine splitGap ?_ step55860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55861⟩, True.intro⟩, step55862⟩, step55863⟩, True.intro⟩, True.intro⟩, step55864⟩, True.intro⟩, step55865⟩, True.intro⟩
  decide +kernel

theorem step55866 : Forces 13 101 10 [1,4,0,2,0,0,6,7,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step55867 : Forces 13 101 10 [1,4,9,2,0,0,6,7,0,0,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step55868 : Forces 13 101 10 [1,4,0,2,9,0,6,7,0,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step107729 : Forces 13 101 11 [1,4,0,2,0,9,6,7,0,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step107730 : Forces 13 101 11 [1,4,10,2,0,9,6,7,0,0,8,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step107731 : Forces 13 101 11 [1,4,0,2,10,9,6,7,0,0,8,3] [] Required := by
  refine priced 10001 [(417,p 0x32c96940949c4a4c34518828c2),(833,p 0x196494a04a4e2c418820c2),(1250,p 0x2a4a52),(417,p 0x5294)] ?_
  decide +kernel

theorem step107732 : Forces 13 101 11 [1,4,0,2,0,9,6,7,10,0,8,3] [] Required := by
  refine priced 10003 [(556,p 0x64c524629029472241482c518828c2),(555,p 0x325a9229481e314824418820c2),(278,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step262228 : Forces 13 101 13 [1,4,0,2,0,9,6,7,0,10,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262229 : Forces 13 101 13 [1,4,12,2,0,9,6,7,0,10,8,3] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step262230 : Forces 13 101 13 [1,4,0,2,12,9,6,7,0,10,8,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step262231 : Forces 13 101 13 [1,4,0,2,0,9,6,7,12,10,8,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step173989 : Forces 13 101 12 [1,4,0,2,0,9,6,7,0,10,8,3] [] Required := by
  refine splitGap ?_ step262228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262229⟩, True.intro⟩, step262230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107733 : Forces 13 101 11 [1,4,0,2,0,9,6,7,0,10,8,3] [] Required := by
  refine advance 10 12 ?_ step173989
  decide +kernel

theorem step55869 : Forces 13 101 10 [1,4,0,2,0,9,6,7,0,0,8,3] [] Required := by
  refine splitGap ?_ step107729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107730⟩, True.intro⟩, step107731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107732⟩, step107733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55870 : Forces 13 101 10 [1,4,0,2,0,0,6,7,9,0,8,3] [] Required := by
  refine priced 9999 [(85,p 0x19314918a40c51caa241482c518828c2),(684,p 0x19314918a40a51c9a241482c518828c2),(513,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step107734 : Forces 13 101 11 [1,4,0,2,0,0,6,7,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step107735 : Forces 13 101 11 [1,4,10,2,0,0,6,7,0,9,8,3] [] Required := by
  refine collision 0 4 9 11 17 ?_
  decide +kernel

theorem step107736 : Forces 13 101 11 [1,4,0,2,10,0,6,7,0,9,8,3] [] Required := by
  refine priced 4999 [(345,p 0x64b4a0524e4c8314418834518828c2),(172,p 0x64b4a0524e44731439882c518828c2)] ?_
  decide +kernel

theorem step262232 : Forces 13 101 13 [1,4,0,2,0,10,6,7,0,9,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262233 : Forces 13 101 13 [1,4,12,2,0,10,6,7,0,9,8,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step262234 : Forces 13 101 13 [1,4,0,2,12,10,6,7,0,9,8,3] [] Required := by
  refine priced 10000 [(455,p 0xc98940a49c4a4c34618830c2),(454,p 0xc98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step262235 : Forces 13 101 13 [1,4,0,2,0,10,6,7,12,9,8,3] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step173990 : Forces 13 101 12 [1,4,0,2,0,10,6,7,0,9,8,3] [] Required := by
  refine splitGap ?_ step262232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262233⟩, True.intro⟩, step262234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107737 : Forces 13 101 11 [1,4,0,2,0,10,6,7,0,9,8,3] [] Required := by
  refine advance 10 12 ?_ step173990
  decide +kernel

theorem step107738 : Forces 13 101 11 [1,4,0,2,0,0,6,7,10,9,8,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step55871 : Forces 13 101 10 [1,4,0,2,0,0,6,7,0,9,8,3] [] Required := by
  refine splitGap ?_ step107734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107735⟩, True.intro⟩, step107736⟩, step107737⟩, True.intro⟩, True.intro⟩, step107738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25234 : Forces 13 101 9 [1,4,0,2,0,0,6,7,0,0,8,3] [] Required := by
  refine splitGap ?_ step55866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55867⟩, True.intro⟩, step55868⟩, step55869⟩, True.intro⟩, True.intro⟩, step55870⟩, step55871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11406 : Forces 13 101 8 [1,4,0,2,0,0,6,7,0,0,0,3] [] Required := by
  refine splitGap ?_ step25228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25229⟩, True.intro⟩, step25230⟩, step25231⟩, True.intro⟩, True.intro⟩, step25232⟩, step25233⟩, step25234⟩, True.intro⟩
  decide +kernel

theorem step11407 : Forces 13 101 8 [1,4,0,2,0,0,6,0,7,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb262925ca41c99e39482c518828c2),(1,p 0xcb2629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step25235 : Forces 13 101 9 [1,4,0,2,0,0,6,0,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step25236 : Forces 13 101 9 [1,4,8,2,0,0,6,0,0,7,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step25237 : Forces 13 101 9 [1,4,0,2,8,0,6,0,0,7,0,3] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8cae520e4c831439882c518828c2),(555,p 0x64c5a8caa520e44831439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step55872 : Forces 13 101 10 [1,4,0,2,0,8,6,0,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step55873 : Forces 13 101 10 [1,4,9,2,0,8,6,0,0,7,0,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step55874 : Forces 13 101 10 [1,4,0,2,9,8,6,0,0,7,0,3] [] Required := by
  refine priced 9999 [(256,p 0x3262d4659310714830a41442083c718838c2),(513,p 0x19316a32a948388418420a2c518828c2),(257,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step107739 : Forces 13 101 11 [1,4,0,2,0,8,6,9,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step107740 : Forces 13 101 11 [1,4,10,2,0,8,6,9,0,7,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step107741 : Forces 13 101 11 [1,4,0,2,10,8,6,9,0,7,0,3] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step107742 : Forces 13 101 11 [1,4,0,2,0,8,6,9,10,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step173991 : Forces 13 101 12 [1,4,0,2,0,8,6,9,0,7,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step173992 : Forces 13 101 12 [1,4,11,2,0,8,6,9,0,7,10,3] [] Required := by
  refine collision 2 4 10 12 13 ?_
  decide +kernel

theorem step173993 : Forces 13 101 12 [1,4,0,2,11,8,6,9,0,7,10,3] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step173994 : Forces 13 101 12 [1,4,0,2,0,8,6,9,11,7,10,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step107743 : Forces 13 101 11 [1,4,0,2,0,8,6,9,0,7,10,3] [] Required := by
  refine splitGap ?_ step173991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173992⟩, True.intro⟩, step173993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55875 : Forces 13 101 10 [1,4,0,2,0,8,6,9,0,7,0,3] [] Required := by
  refine splitGap ?_ step107739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107740⟩, True.intro⟩, step107741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107742⟩, True.intro⟩, step107743⟩, True.intro⟩
  decide +kernel

theorem step55876 : Forces 13 101 10 [1,4,0,2,0,8,6,0,9,7,0,3] [] Required := by
  refine priced 9997 [(370,p 0x3262d431692e520e25061e39482c418820c2),(741,p 0x3262d431692a4a0e21061e39482c418820c2),(370,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step107744 : Forces 13 101 11 [1,4,0,2,0,8,6,0,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step107745 : Forces 13 101 11 [1,4,10,2,0,8,6,0,0,7,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107746 : Forces 13 101 11 [1,4,0,2,10,8,6,0,0,7,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step107747 : Forces 13 101 11 [1,4,0,2,0,8,6,10,0,7,9,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step107748 : Forces 13 101 11 [1,4,0,2,0,8,6,0,10,7,9,3] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step55877 : Forces 13 101 10 [1,4,0,2,0,8,6,0,0,7,9,3] [] Required := by
  refine splitGap ?_ step107744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107745⟩, True.intro⟩, step107746⟩, True.intro⟩, True.intro⟩, step107747⟩, step107748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25238 : Forces 13 101 9 [1,4,0,2,0,8,6,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step55872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55873⟩, True.intro⟩, step55874⟩, True.intro⟩, True.intro⟩, step55875⟩, step55876⟩, True.intro⟩, step55877⟩, True.intro⟩
  decide +kernel

theorem step55878 : Forces 13 101 10 [1,4,0,2,0,0,6,8,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step55879 : Forces 13 101 10 [1,4,9,2,0,0,6,8,0,7,0,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step55880 : Forces 13 101 10 [1,4,0,2,9,0,6,8,0,7,0,3] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step107749 : Forces 13 101 11 [1,4,0,2,0,9,6,8,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step107750 : Forces 13 101 11 [1,4,10,2,0,9,6,8,0,7,0,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step107751 : Forces 13 101 11 [1,4,0,2,10,9,6,8,0,7,0,3] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step107752 : Forces 13 101 11 [1,4,0,2,0,9,6,8,10,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step173995 : Forces 13 101 12 [1,4,0,2,0,9,6,8,0,7,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step173996 : Forces 13 101 12 [1,4,11,2,0,9,6,8,0,7,10,3] [] Required := by
  refine collision 2 4 10 12 13 ?_
  decide +kernel

theorem step173997 : Forces 13 101 12 [1,4,0,2,11,9,6,8,0,7,10,3] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step173998 : Forces 13 101 12 [1,4,0,2,0,9,6,8,11,7,10,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step107753 : Forces 13 101 11 [1,4,0,2,0,9,6,8,0,7,10,3] [] Required := by
  refine splitGap ?_ step173995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173996⟩, True.intro⟩, step173997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55881 : Forces 13 101 10 [1,4,0,2,0,9,6,8,0,7,0,3] [] Required := by
  refine splitGap ?_ step107749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107750⟩, True.intro⟩, step107751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107752⟩, True.intro⟩, step107753⟩, True.intro⟩
  decide +kernel

theorem step55882 : Forces 13 101 10 [1,4,0,2,0,0,6,8,9,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step107754 : Forces 13 101 11 [1,4,0,2,0,0,6,8,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step107755 : Forces 13 101 11 [1,4,10,2,0,0,6,8,0,7,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107756 : Forces 13 101 11 [1,4,0,2,10,0,6,8,0,7,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step107757 : Forces 13 101 11 [1,4,0,2,0,10,6,8,0,7,9,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step107758 : Forces 13 101 11 [1,4,0,2,0,0,6,8,10,7,9,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step55883 : Forces 13 101 10 [1,4,0,2,0,0,6,8,0,7,9,3] [] Required := by
  refine splitGap ?_ step107754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107755⟩, True.intro⟩, step107756⟩, step107757⟩, True.intro⟩, True.intro⟩, step107758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25239 : Forces 13 101 9 [1,4,0,2,0,0,6,8,0,7,0,3] [] Required := by
  refine splitGap ?_ step55878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55879⟩, True.intro⟩, step55880⟩, step55881⟩, True.intro⟩, True.intro⟩, step55882⟩, True.intro⟩, step55883⟩, True.intro⟩
  decide +kernel

theorem step25240 : Forces 13 101 9 [1,4,0,2,0,0,6,0,8,7,0,3] [] Required := by
  refine priced 9998 [(270,p 0x64c5a862d25ca41c89e39482c518828c2),(811,p 0x64c5a862d25ca41c89e39482c418820c2),(270,p 0x64c5a862d254941c79e39482c418820c2)] ?_
  decide +kernel

theorem step55884 : Forces 13 101 10 [1,4,0,2,0,0,6,0,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step55885 : Forces 13 101 10 [1,4,9,2,0,0,6,0,0,7,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step55886 : Forces 13 101 10 [1,4,0,2,9,0,6,0,0,7,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step55887 : Forces 13 101 10 [1,4,0,2,0,9,6,0,0,7,8,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step55888 : Forces 13 101 10 [1,4,0,2,0,0,6,9,0,7,8,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step55889 : Forces 13 101 10 [1,4,0,2,0,0,6,0,9,7,8,3] [] Required := by
  refine priced 80 [(2,p 0x64b41c99e39482c518828c2),(1,p 0x64a41c99e39482c418820c2),(7,p 0x54941c89e39482c418820c2),(1,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step25241 : Forces 13 101 9 [1,4,0,2,0,0,6,0,0,7,8,3] [] Required := by
  refine splitGap ?_ step55884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55885⟩, True.intro⟩, step55886⟩, step55887⟩, True.intro⟩, step55888⟩, step55889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11408 : Forces 13 101 8 [1,4,0,2,0,0,6,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step25235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25236⟩, True.intro⟩, step25237⟩, step25238⟩, True.intro⟩, step25239⟩, step25240⟩, True.intro⟩, step25241⟩, True.intro⟩
  decide +kernel

theorem step25242 : Forces 13 101 9 [1,4,0,2,0,0,6,0,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step25243 : Forces 13 101 9 [1,4,8,2,0,0,6,0,0,0,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step25244 : Forces 13 101 9 [1,4,0,2,8,0,6,0,0,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step55890 : Forces 13 101 10 [1,4,0,2,0,8,6,0,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step55891 : Forces 13 101 10 [1,4,9,2,0,8,6,0,0,0,7,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step55892 : Forces 13 101 10 [1,4,0,2,9,8,6,0,0,0,7,3] [] Required := by
  refine priced 40 [(2,p 0x196592907128308414420834618830c2),(1,p 0x6595c941c420c2c518828c2),(1,p 0x6594c841c420c2c418820c2),(1,p 0xba64210),(4,p 0xaa64210)] ?_
  decide +kernel

theorem step173999 : Forces 13 101 12 [1,4,0,2,0,8,6,9,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174000 : Forces 13 101 12 [1,4,11,2,0,8,6,9,0,0,7,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step174001 : Forces 13 101 12 [1,4,0,2,11,8,6,9,0,0,7,3] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c4a4c34518828c2),(333,p 0x1964b4a04a4e34518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step262236 : Forces 13 101 13 [1,4,0,2,0,8,6,9,11,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262237 : Forces 13 101 13 [1,4,12,2,0,8,6,9,11,0,7,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step262238 : Forces 13 101 13 [1,4,0,2,12,8,6,9,11,0,7,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step262239 : Forces 13 101 13 [1,4,0,2,0,8,6,9,11,12,7,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step174002 : Forces 13 101 12 [1,4,0,2,0,8,6,9,11,0,7,3] [] Required := by
  refine splitGap ?_ step262236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262237⟩, True.intro⟩, step262238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262240 : Forces 13 101 13 [1,4,0,2,0,8,6,9,0,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262241 : Forces 13 101 13 [1,4,12,2,0,8,6,9,0,11,7,3] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step262242 : Forces 13 101 13 [1,4,0,2,12,8,6,9,0,11,7,3] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step262243 : Forces 13 101 13 [1,4,0,2,0,8,6,9,12,11,7,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step174003 : Forces 13 101 12 [1,4,0,2,0,8,6,9,0,11,7,3] [] Required := by
  refine splitGap ?_ step262240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262241⟩, True.intro⟩, step262242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107759 : Forces 13 101 11 [1,4,0,2,0,8,6,9,0,0,7,3] [] Required := by
  refine splitGap ?_ step173999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174000⟩, True.intro⟩, step174001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174002⟩, step174003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55893 : Forces 13 101 10 [1,4,0,2,0,8,6,9,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step107759
  decide +kernel

theorem step55894 : Forces 13 101 10 [1,4,0,2,0,8,6,0,9,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step174004 : Forces 13 101 12 [1,4,0,2,0,8,6,0,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step174005 : Forces 13 101 12 [1,4,11,2,0,8,6,0,0,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step174006 : Forces 13 101 12 [1,4,0,2,11,8,6,0,0,9,7,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step262244 : Forces 13 101 13 [1,4,0,2,0,8,6,11,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262245 : Forces 13 101 13 [1,4,12,2,0,8,6,11,0,9,7,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step262246 : Forces 13 101 13 [1,4,0,2,12,8,6,11,0,9,7,3] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step262247 : Forces 13 101 13 [1,4,0,2,0,8,6,11,12,9,7,3] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step174007 : Forces 13 101 12 [1,4,0,2,0,8,6,11,0,9,7,3] [] Required := by
  refine splitGap ?_ step262244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262245⟩, True.intro⟩, step262246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174008 : Forces 13 101 12 [1,4,0,2,0,8,6,0,11,9,7,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step107760 : Forces 13 101 11 [1,4,0,2,0,8,6,0,0,9,7,3] [] Required := by
  refine splitGap ?_ step174004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174005⟩, True.intro⟩, step174006⟩, True.intro⟩, True.intro⟩, step174007⟩, step174008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55895 : Forces 13 101 10 [1,4,0,2,0,8,6,0,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step107760
  decide +kernel

theorem step25245 : Forces 13 101 9 [1,4,0,2,0,8,6,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step55890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55891⟩, True.intro⟩, step55892⟩, True.intro⟩, True.intro⟩, step55893⟩, step55894⟩, step55895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55896 : Forces 13 101 10 [1,4,0,2,0,0,6,8,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step55897 : Forces 13 101 10 [1,4,9,2,0,0,6,8,0,0,7,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step55898 : Forces 13 101 10 [1,4,0,2,9,0,6,8,0,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step174009 : Forces 13 101 12 [1,4,0,2,0,9,6,8,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174010 : Forces 13 101 12 [1,4,11,2,0,9,6,8,0,0,7,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step174011 : Forces 13 101 12 [1,4,0,2,11,9,6,8,0,0,7,3] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c4a4c34518828c2),(333,p 0x1964b4a04a4e34518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step262248 : Forces 13 101 13 [1,4,0,2,0,9,6,8,11,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262249 : Forces 13 101 13 [1,4,12,2,0,9,6,8,11,0,7,3] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step262250 : Forces 13 101 13 [1,4,0,2,12,9,6,8,11,0,7,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step262251 : Forces 13 101 13 [1,4,0,2,0,9,6,8,11,12,7,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step174012 : Forces 13 101 12 [1,4,0,2,0,9,6,8,11,0,7,3] [] Required := by
  refine splitGap ?_ step262248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262249⟩, True.intro⟩, step262250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262252 : Forces 13 101 13 [1,4,0,2,0,9,6,8,0,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262253 : Forces 13 101 13 [1,4,12,2,0,9,6,8,0,11,7,3] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step262254 : Forces 13 101 13 [1,4,0,2,12,9,6,8,0,11,7,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step262255 : Forces 13 101 13 [1,4,0,2,0,9,6,8,12,11,7,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step174013 : Forces 13 101 12 [1,4,0,2,0,9,6,8,0,11,7,3] [] Required := by
  refine splitGap ?_ step262252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262253⟩, True.intro⟩, step262254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107761 : Forces 13 101 11 [1,4,0,2,0,9,6,8,0,0,7,3] [] Required := by
  refine splitGap ?_ step174009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174010⟩, True.intro⟩, step174011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174012⟩, step174013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55899 : Forces 13 101 10 [1,4,0,2,0,9,6,8,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step107761
  decide +kernel

theorem step174014 : Forces 13 101 12 [1,4,0,2,0,0,6,8,9,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step174015 : Forces 13 101 12 [1,4,11,2,0,0,6,8,9,0,7,3] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step174016 : Forces 13 101 12 [1,4,0,2,11,0,6,8,9,0,7,3] [] Required := by
  refine priced 9998 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(345,p 0xc98a48c520528e4c8314418834518828c2),(344,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step174017 : Forces 13 101 12 [1,4,0,2,0,11,6,8,9,0,7,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step174018 : Forces 13 101 12 [1,4,0,2,0,0,6,8,9,11,7,3] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step107762 : Forces 13 101 11 [1,4,0,2,0,0,6,8,9,0,7,3] [] Required := by
  refine splitGap ?_ step174014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174015⟩, True.intro⟩, step174016⟩, step174017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55900 : Forces 13 101 10 [1,4,0,2,0,0,6,8,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step107762
  decide +kernel

theorem step174019 : Forces 13 101 12 [1,4,0,2,0,0,6,8,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step174020 : Forces 13 101 12 [1,4,11,2,0,0,6,8,0,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step262256 : Forces 13 101 13 [1,4,0,2,11,0,6,8,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step262257 : Forces 13 101 13 [1,4,12,2,11,0,6,8,0,9,7,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step432982 : Forces 13 101 16 [1,4,0,2,11,12,6,8,0,9,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432983 : Forces 13 101 16 [1,4,15,2,11,12,6,8,0,9,7,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step432984 : Forces 13 101 16 [1,4,0,2,11,12,6,8,15,9,7,3] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step405925 : Forces 13 101 15 [1,4,0,2,11,12,6,8,0,9,7,3] [] Required := by
  refine splitGap ?_ step432982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353096 : Forces 13 101 14 [1,4,0,2,11,12,6,8,0,9,7,3] [] Required := by
  refine advance 6 8 ?_ step405925
  decide +kernel

theorem step262258 : Forces 13 101 13 [1,4,0,2,11,12,6,8,0,9,7,3] [] Required := by
  refine advance 3 5 ?_ step353096
  decide +kernel

theorem step262259 : Forces 13 101 13 [1,4,0,2,11,0,6,8,12,9,7,3] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step174021 : Forces 13 101 12 [1,4,0,2,11,0,6,8,0,9,7,3] [] Required := by
  refine splitGap ?_ step262256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262257⟩, True.intro⟩, True.intro⟩, step262258⟩, True.intro⟩, True.intro⟩, step262259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262260 : Forces 13 101 13 [1,4,0,2,0,11,6,8,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262261 : Forces 13 101 13 [1,4,12,2,0,11,6,8,0,9,7,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step262262 : Forces 13 101 13 [1,4,0,2,12,11,6,8,0,9,7,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step262263 : Forces 13 101 13 [1,4,0,2,0,11,6,8,12,9,7,3] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step174022 : Forces 13 101 12 [1,4,0,2,0,11,6,8,0,9,7,3] [] Required := by
  refine splitGap ?_ step262260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262261⟩, True.intro⟩, step262262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174023 : Forces 13 101 12 [1,4,0,2,0,0,6,8,11,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step107763 : Forces 13 101 11 [1,4,0,2,0,0,6,8,0,9,7,3] [] Required := by
  refine splitGap ?_ step174019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174020⟩, True.intro⟩, step174021⟩, step174022⟩, True.intro⟩, True.intro⟩, step174023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55901 : Forces 13 101 10 [1,4,0,2,0,0,6,8,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step107763
  decide +kernel

theorem step25246 : Forces 13 101 9 [1,4,0,2,0,0,6,8,0,0,7,3] [] Required := by
  refine splitGap ?_ step55896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55897⟩, True.intro⟩, step55898⟩, step55899⟩, True.intro⟩, True.intro⟩, step55900⟩, step55901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55902 : Forces 13 101 10 [1,4,0,2,0,0,6,0,8,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step55903 : Forces 13 101 10 [1,4,9,2,0,0,6,0,8,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step55904 : Forces 13 101 10 [1,4,0,2,9,0,6,0,8,0,7,3] [] Required := by
  refine priced 9997 [(357,p 0x19314932520e4c8314418834518828c2),(714,p 0x1931492e4a0e44731439882c518828c2),(715,p 0x14a508420318c),(357,p 0x318c)] ?_
  decide +kernel

theorem step55905 : Forces 13 101 10 [1,4,0,2,0,9,6,0,8,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step174024 : Forces 13 101 12 [1,4,0,2,0,0,6,9,8,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step174025 : Forces 13 101 12 [1,4,11,2,0,0,6,9,8,0,7,3] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step174026 : Forces 13 101 12 [1,4,0,2,11,0,6,9,8,0,7,3] [] Required := by
  refine priced 9998 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(345,p 0xc98a48c520528e4c8314418834518828c2),(344,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step174027 : Forces 13 101 12 [1,4,0,2,0,11,6,9,8,0,7,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step174028 : Forces 13 101 12 [1,4,0,2,0,0,6,9,8,11,7,3] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step107764 : Forces 13 101 11 [1,4,0,2,0,0,6,9,8,0,7,3] [] Required := by
  refine splitGap ?_ step174024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174025⟩, True.intro⟩, step174026⟩, step174027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55906 : Forces 13 101 10 [1,4,0,2,0,0,6,9,8,0,7,3] [] Required := by
  refine advance 10 12 ?_ step107764
  decide +kernel

theorem step55907 : Forces 13 101 10 [1,4,0,2,0,0,6,0,8,9,7,3] [] Required := by
  refine priced 80 [(2,p 0x64b41c99e39482c518828c2),(1,p 0x64a41c99e39482c418820c2),(7,p 0x54941c89e39482c418820c2),(1,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step25247 : Forces 13 101 9 [1,4,0,2,0,0,6,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step55902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55903⟩, True.intro⟩, step55904⟩, step55905⟩, True.intro⟩, step55906⟩, True.intro⟩, step55907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55908 : Forces 13 101 10 [1,4,0,2,0,0,6,0,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step55909 : Forces 13 101 10 [1,4,9,2,0,0,6,0,0,8,7,3] [] Required := by
  refine collision 1 4 9 11 15 ?_
  decide +kernel

theorem step55910 : Forces 13 101 10 [1,4,0,2,9,0,6,0,0,8,7,3] [] Required := by
  refine priced 10001 [(556,p 0xcae520e44831439882c518828c2),(555,p 0xcaa4a0e44731439882c518828c2),(1111,p 0x4c8420318c),(556,p 0x8420318c)] ?_
  decide +kernel

theorem step55911 : Forces 13 101 10 [1,4,0,2,0,9,6,0,0,8,7,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step55912 : Forces 13 101 10 [1,4,0,2,0,0,6,9,0,8,7,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step55913 : Forces 13 101 10 [1,4,0,2,0,0,6,0,9,8,7,3] [] Required := by
  refine priced 80 [(2,p 0x64b41c99e39482c518828c2),(1,p 0x64a41c99e39482c418820c2),(7,p 0x54941c89e39482c418820c2),(1,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step25248 : Forces 13 101 9 [1,4,0,2,0,0,6,0,0,8,7,3] [] Required := by
  refine splitGap ?_ step55908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55909⟩, True.intro⟩, step55910⟩, step55911⟩, True.intro⟩, step55912⟩, step55913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11409 : Forces 13 101 8 [1,4,0,2,0,0,6,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step25242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25243⟩, True.intro⟩, step25244⟩, step25245⟩, True.intro⟩, step25246⟩, step25247⟩, step25248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11410 : Forces 13 101 8 [1,4,0,2,0,0,0,6,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step11411 : Forces 13 101 8 [1,4,7,2,0,0,0,6,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134d11ca40a51852882942),(1,p 0x1965925282689e3148),(1,p 0x1965325282279a2948)] ?_
  decide +kernel

end Pure13L101
