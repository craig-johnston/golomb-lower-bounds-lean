import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step80311 : Forces 13 101 10 [1,5,0,8,0,0,3,4,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step80312 : Forces 13 101 10 [1,5,9,8,0,0,3,4,0,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0x65954a4a0524e4511ca40a51852882942),(1429,p 0xcb2a92940949c8962948)] ?_
  decide +kernel

theorem step80313 : Forces 13 101 10 [1,5,0,8,9,0,3,4,0,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0x65964c4a05a4e4c8314418834518828c2),(527,p 0x6595ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step80314 : Forces 13 101 10 [1,5,0,8,0,9,3,4,0,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x6595ca4a0524e25262239482c418820c2),(1,p 0x64a52818c6)] ?_
  decide +kernel

theorem step80315 : Forces 13 101 10 [1,5,0,8,0,0,3,4,9,0,0,2] [] Required := by
  refine priced 9999 [(556,p 0x659314918a40c51caa2414834518828c2),(277,p 0x659314916a40a51c9a239482c518828c2),(278,p 0x64a528896294824418820c2)] ?_
  decide +kernel

theorem step140977 : Forces 13 101 11 [1,5,0,8,0,0,3,4,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step140978 : Forces 13 101 11 [1,5,10,8,0,0,3,4,0,9,0,2] [] Required := by
  refine priced 10002 [(556,p 0x3262d464a4a0524e4d11ca40a51852882942),(833,p 0x64c5a8a92940949c89a2948),(833,p 0x3262d44c94a07962948)] ?_
  decide +kernel

theorem step140979 : Forces 13 101 11 [1,5,0,8,10,0,3,4,0,9,0,2] [] Required := by
  refine priced 119 [(1,p 0x3262d464c4a0624e549314418844718838c2),(4,p 0x3262d464c4a05a4e4c8314418834518828c2),(7,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step140980 : Forces 13 101 11 [1,5,0,8,0,10,3,4,0,9,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d454a4a0524e252622394824418820c2),(417,p 0x19316a2a5250252722314824418820c2),(417,p 0x19316a2a525025271e294824418820c2),(3333,p 0x5ad6)] ?_
  decide +kernel

theorem step140981 : Forces 13 101 11 [1,5,0,8,0,0,3,4,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step218620 : Forces 13 101 12 [1,5,0,8,0,0,3,4,0,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step218621 : Forces 13 101 12 [1,5,11,8,0,0,3,4,0,9,10,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step218622 : Forces 13 101 12 [1,5,0,8,11,0,3,4,0,9,10,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step382905 : Forces 13 101 14 [1,5,0,8,0,11,3,4,0,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step382906 : Forces 13 101 14 [1,5,13,8,0,11,3,4,0,9,10,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step382907 : Forces 13 101 14 [1,5,0,8,13,11,3,4,0,9,10,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step382908 : Forces 13 101 14 [1,5,0,8,0,11,3,4,13,9,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step311742 : Forces 13 101 13 [1,5,0,8,0,11,3,4,0,9,10,2] [] Required := by
  refine splitGap ?_ step382905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382906⟩, True.intro⟩, step382907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218623 : Forces 13 101 12 [1,5,0,8,0,11,3,4,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step311742
  decide +kernel

theorem step218624 : Forces 13 101 12 [1,5,0,8,0,0,3,4,11,9,10,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step140982 : Forces 13 101 11 [1,5,0,8,0,0,3,4,0,9,10,2] [] Required := by
  refine splitGap ?_ step218620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218621⟩, True.intro⟩, step218622⟩, step218623⟩, True.intro⟩, True.intro⟩, step218624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80316 : Forces 13 101 10 [1,5,0,8,0,0,3,4,0,9,0,2] [] Required := by
  refine splitGap ?_ step140977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140978⟩, True.intro⟩, step140979⟩, step140980⟩, True.intro⟩, True.intro⟩, step140981⟩, True.intro⟩, step140982⟩, True.intro⟩
  decide +kernel

theorem step140983 : Forces 13 101 11 [1,5,0,8,0,0,3,4,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step140984 : Forces 13 101 11 [1,5,10,8,0,0,3,4,0,0,9,2] [] Required := by
  refine priced 4 [(1,p 0x65525281293913452902946)] ?_
  decide +kernel

theorem step311743 : Forces 13 101 13 [1,5,0,8,10,0,3,4,0,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step311744 : Forces 13 101 13 [1,5,12,8,10,0,3,4,0,0,9,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step311745 : Forces 13 101 13 [1,5,0,8,10,12,3,4,0,0,9,2] [] Required := by
  refine priced 16 [(1,p 0xcb2625031271493094944a4844718838c2),(3,p 0x5294)] ?_
  decide +kernel

theorem step311746 : Forces 13 101 13 [1,5,0,8,10,0,3,4,12,0,9,2] [] Required := by
  refine priced 10003 [(270,p 0xc98a48c520628e54931441883c518828c2),(271,p 0xc98a48c520628e54931441882c518828c2),(270,p 0xc98a48c5205a8e4c931441882c518828c2)] ?_
  decide +kernel

theorem step382909 : Forces 13 101 14 [1,5,0,8,10,0,3,4,0,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382910 : Forces 13 101 14 [1,5,13,8,10,0,3,4,0,12,9,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step382911 : Forces 13 101 14 [1,5,0,8,10,13,3,4,0,12,9,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step382912 : Forces 13 101 14 [1,5,0,8,10,0,3,4,13,12,9,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step311747 : Forces 13 101 13 [1,5,0,8,10,0,3,4,0,12,9,2] [] Required := by
  refine splitGap ?_ step382909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382910⟩, True.intro⟩, True.intro⟩, step382911⟩, True.intro⟩, True.intro⟩, step382912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218625 : Forces 13 101 12 [1,5,0,8,10,0,3,4,0,0,9,2] [] Required := by
  refine splitGap ?_ step311743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311744⟩, True.intro⟩, True.intro⟩, step311745⟩, True.intro⟩, True.intro⟩, step311746⟩, step311747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140985 : Forces 13 101 11 [1,5,0,8,10,0,3,4,0,0,9,2] [] Required := by
  refine advance 10 12 ?_ step218625
  decide +kernel

theorem step311748 : Forces 13 101 13 [1,5,0,8,0,10,3,4,0,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step311749 : Forces 13 101 13 [1,5,12,8,0,10,3,4,0,0,9,2] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step311750 : Forces 13 101 13 [1,5,0,8,12,10,3,4,0,0,9,2] [] Required := by
  refine priced 16 [(1,p 0xcb2625031271493094944a4844718838c2),(3,p 0x5294)] ?_
  decide +kernel

theorem step311751 : Forces 13 101 13 [1,5,0,8,0,10,3,4,12,0,9,2] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step421501 : Forces 13 101 15 [1,5,0,8,0,10,3,4,0,12,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step421502 : Forces 13 101 15 [1,5,14,8,0,10,3,4,0,12,9,2] [] Required := by
  refine priced 4 [(1,p 0x2a4a5025271e2948)] ?_
  decide +kernel

theorem step439929 : Forces 13 101 16 [1,5,0,8,14,10,3,4,0,12,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step439930 : Forces 13 101 16 [1,5,15,8,14,10,3,4,0,12,9,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step439931 : Forces 13 101 16 [1,5,0,8,14,10,3,4,15,12,9,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step421503 : Forces 13 101 15 [1,5,0,8,14,10,3,4,0,12,9,2] [] Required := by
  refine splitGap ?_ step439929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421504 : Forces 13 101 15 [1,5,0,8,0,10,3,4,14,12,9,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step382913 : Forces 13 101 14 [1,5,0,8,0,10,3,4,0,12,9,2] [] Required := by
  refine splitGap ?_ step421501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421502⟩, True.intro⟩, step421503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311752 : Forces 13 101 13 [1,5,0,8,0,10,3,4,0,12,9,2] [] Required := by
  refine advance 5 7 ?_ step382913
  decide +kernel

theorem step218626 : Forces 13 101 12 [1,5,0,8,0,10,3,4,0,0,9,2] [] Required := by
  refine splitGap ?_ step311748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311749⟩, True.intro⟩, step311750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311751⟩, step311752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140986 : Forces 13 101 11 [1,5,0,8,0,10,3,4,0,0,9,2] [] Required := by
  refine advance 10 12 ?_ step218626
  decide +kernel

theorem step140987 : Forces 13 101 11 [1,5,0,8,0,0,3,4,10,0,9,2] [] Required := by
  refine priced 10001 [(385,p 0x19314918a40c51caa641483c518828c2),(384,p 0x19314918a40c51c9a239482c518828c2),(385,p 0xa528896294824418820c2)] ?_
  decide +kernel

theorem step311753 : Forces 13 101 13 [1,5,0,8,0,0,3,4,0,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step311754 : Forces 13 101 13 [1,5,12,8,0,0,3,4,0,10,9,2] [] Required := by
  refine priced 4 [(1,p 0xa92940949c89a2948)] ?_
  decide +kernel

theorem step382914 : Forces 13 101 14 [1,5,0,8,12,0,3,4,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382915 : Forces 13 101 14 [1,5,13,8,12,0,3,4,0,10,9,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step382916 : Forces 13 101 14 [1,5,0,8,12,13,3,4,0,10,9,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step382917 : Forces 13 101 14 [1,5,0,8,12,0,3,4,13,10,9,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step311755 : Forces 13 101 13 [1,5,0,8,12,0,3,4,0,10,9,2] [] Required := by
  refine splitGap ?_ step382914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382915⟩, True.intro⟩, True.intro⟩, step382916⟩, True.intro⟩, True.intro⟩, step382917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311756 : Forces 13 101 13 [1,5,0,8,0,12,3,4,0,10,9,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step311757 : Forces 13 101 13 [1,5,0,8,0,0,3,4,12,10,9,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step218627 : Forces 13 101 12 [1,5,0,8,0,0,3,4,0,10,9,2] [] Required := by
  refine splitGap ?_ step311753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311754⟩, True.intro⟩, step311755⟩, step311756⟩, True.intro⟩, True.intro⟩, step311757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140988 : Forces 13 101 11 [1,5,0,8,0,0,3,4,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step218627
  decide +kernel

theorem step80317 : Forces 13 101 10 [1,5,0,8,0,0,3,4,0,0,9,2] [] Required := by
  refine splitGap ?_ step140983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140984⟩, True.intro⟩, step140985⟩, step140986⟩, True.intro⟩, True.intro⟩, step140987⟩, step140988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38313 : Forces 13 101 9 [1,5,0,8,0,0,3,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step80311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80312⟩, True.intro⟩, step80313⟩, step80314⟩, True.intro⟩, True.intro⟩, step80315⟩, step80316⟩, step80317⟩, True.intro⟩
  decide +kernel

theorem step80318 : Forces 13 101 10 [1,5,0,0,8,0,3,4,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step140989 : Forces 13 101 11 [1,5,9,0,8,0,3,4,0,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step140990 : Forces 13 101 11 [1,5,9,10,8,0,3,4,0,0,0,2] [] Required := by
  refine priced 10002 [(556,p 0xcb2c98940b49c99062883103186),(555,p 0x65954a4a0524e4483143188),(556,p 0x2e5294)] ?_
  decide +kernel

theorem step140991 : Forces 13 101 11 [1,5,9,0,8,10,3,4,0,0,0,2] [] Required := by
  refine priced 9996 [(333,p 0x32cb26250312718930a49499041882084102),(223,p 0xcb2a92940949c2908),(1166,p 0x6594c94a02908),(222,p 0x6554c94a02108)] ?_
  decide +kernel

theorem step140992 : Forces 13 101 11 [1,5,9,0,8,0,3,4,10,0,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step140993 : Forces 13 101 11 [1,5,9,0,8,0,3,4,0,10,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step218628 : Forces 13 101 12 [1,5,9,0,8,0,3,4,0,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step218629 : Forces 13 101 12 [1,5,9,11,8,0,3,4,0,0,10,2] [] Required := by
  refine priced 9998 [(385,p 0x195ca4a0524e4483143988),(769,p 0xcae5250292722418a),(384,p 0xcaa5250252722418a)] ?_
  decide +kernel

theorem step218630 : Forces 13 101 12 [1,5,9,0,8,11,3,4,0,0,10,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step218631 : Forces 13 101 12 [1,5,9,0,8,0,3,4,11,0,10,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step382918 : Forces 13 101 14 [1,5,9,0,8,0,3,4,0,11,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step382919 : Forces 13 101 14 [1,5,9,13,8,0,3,4,0,11,10,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step382920 : Forces 13 101 14 [1,5,9,0,8,13,3,4,0,11,10,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step382921 : Forces 13 101 14 [1,5,9,0,8,0,3,4,13,11,10,2] [] Required := by
  refine priced 11 [(1,p 0x4c931478c41852082902)] ?_
  decide +kernel

theorem step311758 : Forces 13 101 13 [1,5,9,0,8,0,3,4,0,11,10,2] [] Required := by
  refine splitGap ?_ step382918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382919⟩, True.intro⟩, step382920⟩, True.intro⟩, True.intro⟩, step382921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218632 : Forces 13 101 12 [1,5,9,0,8,0,3,4,0,11,10,2] [] Required := by
  refine advance 10 12 ?_ step311758
  decide +kernel

theorem step140994 : Forces 13 101 11 [1,5,9,0,8,0,3,4,0,0,10,2] [] Required := by
  refine splitGap ?_ step218628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218629⟩, True.intro⟩, step218630⟩, True.intro⟩, True.intro⟩, step218631⟩, step218632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80319 : Forces 13 101 10 [1,5,9,0,8,0,3,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step140989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140990⟩, True.intro⟩, step140991⟩, True.intro⟩, True.intro⟩, step140992⟩, step140993⟩, step140994⟩, True.intro⟩
  decide +kernel

theorem step80320 : Forces 13 101 10 [1,5,0,9,8,0,3,4,0,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0x65964c4a05a4e4c8314418834518828c2),(527,p 0x6595ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step80321 : Forces 13 101 10 [1,5,0,0,8,9,3,4,0,0,0,2] [] Required := by
  refine priced 5002 [(151,p 0x65964c4a0624e31261492934c818840c2),(43,p 0x65964c4a0624e31261492932c518828c2),(582,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step80322 : Forces 13 101 10 [1,5,0,0,8,0,3,4,9,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x659314918a40c51c992629134518828c2),(1667,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step140995 : Forces 13 101 11 [1,5,0,0,8,0,3,4,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step140996 : Forces 13 101 11 [1,5,10,0,8,0,3,4,0,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step140997 : Forces 13 101 11 [1,5,0,10,8,0,3,4,0,9,0,2] [] Required := by
  refine priced 119 [(1,p 0x3262d464c4a0624e549314418844718838c2),(4,p 0x3262d464c4a05a4e4c8314418834518828c2),(7,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step140998 : Forces 13 101 11 [1,5,0,0,8,10,3,4,0,9,0,2] [] Required := by
  refine priced 9994 [(120,p 0x3262d464c4a0624e312618929544818840c2),(121,p 0x3262d464c4a0624e312618929544718838c2),(120,p 0x3262d464c4a0624e292614929344718838c2),(1326,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step140999 : Forces 13 101 11 [1,5,0,0,8,0,3,4,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step218633 : Forces 13 101 12 [1,5,0,0,8,0,3,4,0,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step382922 : Forces 13 101 14 [1,5,11,0,8,0,3,4,0,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step382923 : Forces 13 101 14 [1,5,11,13,8,0,3,4,0,9,10,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step382924 : Forces 13 101 14 [1,5,11,0,8,13,3,4,0,9,10,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step382925 : Forces 13 101 14 [1,5,11,0,8,0,3,4,13,9,10,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step311759 : Forces 13 101 13 [1,5,11,0,8,0,3,4,0,9,10,2] [] Required := by
  refine splitGap ?_ step382922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382923⟩, True.intro⟩, step382924⟩, True.intro⟩, True.intro⟩, step382925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218634 : Forces 13 101 12 [1,5,11,0,8,0,3,4,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step311759
  decide +kernel

theorem step218635 : Forces 13 101 12 [1,5,0,11,8,0,3,4,0,9,10,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step218636 : Forces 13 101 12 [1,5,0,0,8,11,3,4,0,9,10,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step218637 : Forces 13 101 12 [1,5,0,0,8,0,3,4,11,9,10,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step141000 : Forces 13 101 11 [1,5,0,0,8,0,3,4,0,9,10,2] [] Required := by
  refine splitGap ?_ step218633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218634⟩, step218635⟩, True.intro⟩, step218636⟩, True.intro⟩, True.intro⟩, step218637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80323 : Forces 13 101 10 [1,5,0,0,8,0,3,4,0,9,0,2] [] Required := by
  refine splitGap ?_ step140995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140996⟩, step140997⟩, True.intro⟩, step140998⟩, True.intro⟩, True.intro⟩, step140999⟩, True.intro⟩, step141000⟩, True.intro⟩
  decide +kernel

theorem step141001 : Forces 13 101 11 [1,5,0,0,8,0,3,4,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step311760 : Forces 13 101 13 [1,5,10,0,8,0,3,4,0,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step382926 : Forces 13 101 14 [1,5,10,12,8,0,3,4,0,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step382927 : Forces 13 101 14 [1,5,10,12,8,13,3,4,0,0,9,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step382928 : Forces 13 101 14 [1,5,10,12,8,0,3,4,13,0,9,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step382929 : Forces 13 101 14 [1,5,10,12,8,0,3,4,0,13,9,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step311761 : Forces 13 101 13 [1,5,10,12,8,0,3,4,0,0,9,2] [] Required := by
  refine splitGap ?_ step382926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382927⟩, True.intro⟩, True.intro⟩, step382928⟩, step382929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311762 : Forces 13 101 13 [1,5,10,0,8,12,3,4,0,0,9,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step311763 : Forces 13 101 13 [1,5,10,0,8,0,3,4,12,0,9,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step382930 : Forces 13 101 14 [1,5,10,0,8,0,3,4,0,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step382931 : Forces 13 101 14 [1,5,10,13,8,0,3,4,0,12,9,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step382932 : Forces 13 101 14 [1,5,10,0,8,13,3,4,0,12,9,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step382933 : Forces 13 101 14 [1,5,10,0,8,0,3,4,13,12,9,2] [] Required := by
  refine priced 11 [(1,p 0x4c931478c41852082902)] ?_
  decide +kernel

theorem step311764 : Forces 13 101 13 [1,5,10,0,8,0,3,4,0,12,9,2] [] Required := by
  refine splitGap ?_ step382930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382931⟩, True.intro⟩, step382932⟩, True.intro⟩, True.intro⟩, step382933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218638 : Forces 13 101 12 [1,5,10,0,8,0,3,4,0,0,9,2] [] Required := by
  refine splitGap ?_ step311760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311761⟩, True.intro⟩, step311762⟩, True.intro⟩, True.intro⟩, step311763⟩, step311764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141002 : Forces 13 101 11 [1,5,10,0,8,0,3,4,0,0,9,2] [] Required := by
  refine advance 10 12 ?_ step218638
  decide +kernel

theorem step311765 : Forces 13 101 13 [1,5,0,10,8,0,3,4,0,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step311766 : Forces 13 101 13 [1,5,12,10,8,0,3,4,0,0,9,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step311767 : Forces 13 101 13 [1,5,0,10,8,12,3,4,0,0,9,2] [] Required := by
  refine priced 16 [(1,p 0xcb2625031271493094944a4844718838c2),(3,p 0x5294)] ?_
  decide +kernel

theorem step311768 : Forces 13 101 13 [1,5,0,10,8,0,3,4,12,0,9,2] [] Required := by
  refine priced 10003 [(270,p 0xc98a48c520628e54931441883c518828c2),(271,p 0xc98a48c520628e54931441882c518828c2),(270,p 0xc98a48c5205a8e4c931441882c518828c2)] ?_
  decide +kernel

theorem step382934 : Forces 13 101 14 [1,5,0,10,8,0,3,4,0,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382935 : Forces 13 101 14 [1,5,13,10,8,0,3,4,0,12,9,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step382936 : Forces 13 101 14 [1,5,0,10,8,13,3,4,0,12,9,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step382937 : Forces 13 101 14 [1,5,0,10,8,0,3,4,13,12,9,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step311769 : Forces 13 101 13 [1,5,0,10,8,0,3,4,0,12,9,2] [] Required := by
  refine splitGap ?_ step382934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382935⟩, True.intro⟩, True.intro⟩, step382936⟩, True.intro⟩, True.intro⟩, step382937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218639 : Forces 13 101 12 [1,5,0,10,8,0,3,4,0,0,9,2] [] Required := by
  refine splitGap ?_ step311765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311766⟩, True.intro⟩, True.intro⟩, step311767⟩, True.intro⟩, True.intro⟩, step311768⟩, step311769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141003 : Forces 13 101 11 [1,5,0,10,8,0,3,4,0,0,9,2] [] Required := by
  refine advance 10 12 ?_ step218639
  decide +kernel

theorem step141004 : Forces 13 101 11 [1,5,0,0,8,10,3,4,0,0,9,2] [] Required := by
  refine priced 4 [(1,p 0x655252812938d24318818c2)] ?_
  decide +kernel

theorem step141005 : Forces 13 101 11 [1,5,0,0,8,0,3,4,10,0,9,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c99262913c518828c2),(1,p 0x19314918a40c51c992628f2c518828c2),(1,p 0x19314916a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step311770 : Forces 13 101 13 [1,5,0,0,8,0,3,4,0,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step382938 : Forces 13 101 14 [1,5,12,0,8,0,3,4,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step382939 : Forces 13 101 14 [1,5,12,13,8,0,3,4,0,10,9,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step382940 : Forces 13 101 14 [1,5,12,0,8,13,3,4,0,10,9,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step382941 : Forces 13 101 14 [1,5,12,0,8,0,3,4,13,10,9,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step311771 : Forces 13 101 13 [1,5,12,0,8,0,3,4,0,10,9,2] [] Required := by
  refine splitGap ?_ step382938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382939⟩, True.intro⟩, step382940⟩, True.intro⟩, True.intro⟩, step382941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382942 : Forces 13 101 14 [1,5,0,12,8,0,3,4,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382943 : Forces 13 101 14 [1,5,13,12,8,0,3,4,0,10,9,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step382944 : Forces 13 101 14 [1,5,0,12,8,13,3,4,0,10,9,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step382945 : Forces 13 101 14 [1,5,0,12,8,0,3,4,13,10,9,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step311772 : Forces 13 101 13 [1,5,0,12,8,0,3,4,0,10,9,2] [] Required := by
  refine splitGap ?_ step382942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382943⟩, True.intro⟩, True.intro⟩, step382944⟩, True.intro⟩, True.intro⟩, step382945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311773 : Forces 13 101 13 [1,5,0,0,8,12,3,4,0,10,9,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step311774 : Forces 13 101 13 [1,5,0,0,8,0,3,4,12,10,9,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step218640 : Forces 13 101 12 [1,5,0,0,8,0,3,4,0,10,9,2] [] Required := by
  refine splitGap ?_ step311770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311771⟩, step311772⟩, True.intro⟩, step311773⟩, True.intro⟩, True.intro⟩, step311774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141006 : Forces 13 101 11 [1,5,0,0,8,0,3,4,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step218640
  decide +kernel

theorem step80324 : Forces 13 101 10 [1,5,0,0,8,0,3,4,0,0,9,2] [] Required := by
  refine splitGap ?_ step141001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141002⟩, step141003⟩, True.intro⟩, step141004⟩, True.intro⟩, True.intro⟩, step141005⟩, step141006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38314 : Forces 13 101 9 [1,5,0,0,8,0,3,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step80318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80319⟩, step80320⟩, True.intro⟩, step80321⟩, True.intro⟩, True.intro⟩, step80322⟩, step80323⟩, step80324⟩, True.intro⟩
  decide +kernel

theorem step38315 : Forces 13 101 9 [1,5,0,0,0,8,3,4,0,0,0,2] [] Required := by
  refine priced 9997 [(119,p 0xcb2c98940c49c624c55344818840c2),(238,p 0xcb2b94940a49c4a4c44f24418820c2),(833,p 0xcb2a94940a49c4a4c44b24418820c2),(1429,p 0x64a52859218c6)] ?_
  decide +kernel

theorem step38316 : Forces 13 101 9 [1,5,0,0,0,0,3,4,8,0,0,2] [] Required := by
  refine priced 13 [(1,p 0xcb26292314818a3954d134518828c2)] ?_
  decide +kernel

end Pure13L101
