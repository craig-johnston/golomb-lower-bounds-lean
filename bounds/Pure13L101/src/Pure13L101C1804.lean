import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19928 : Forces 13 101 8 [2,1,0,0,0,0,6,5,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19659312812939344f2c518828c2),(1,p 0x1965925281293913cd24418820c2),(1,p 0xcb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step19929 : Forces 13 101 8 [2,1,7,0,0,0,6,5,0,0,0,4] [] Required := by
  refine priced 10000 [(156,p 0xcb2c96940a49c9a268a41852082902),(469,p 0xcb2b94940949c8a258a41852082902),(156,p 0xcb2b94940949c89a58a41852082902),(157,p 0xcb2b94940949c89a58a41852082102),(468,p 0xcb2a94940949c89a58841842082102),(156,p 0x195494a47962108),(1251,p 0x65525291e294a),(156,p 0x64a528294a)] ?_
  decide +kernel

theorem step44976 : Forces 13 101 9 [2,1,0,7,0,0,6,5,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step44977 : Forces 13 101 9 [2,1,8,7,0,0,6,5,0,0,0,4] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step44978 : Forces 13 101 9 [2,1,0,7,8,0,6,5,0,0,0,4] [] Required := by
  refine priced 10001 [(556,p 0x65964c4a0524e4c831441882c518828c2),(555,p 0x65964a4a04a4e44831439882c518828c2),(556,p 0x2e5294)] ?_
  decide +kernel

theorem step44979 : Forces 13 101 9 [2,1,0,7,0,8,6,5,0,0,0,4] [] Required := by
  refine priced 10002 [(357,p 0x65964c4a0624e29262241482c518828c2),(119,p 0x65964b4a0524e25262241482c518828c2),(953,p 0x32caa4a5025271e314824418820c2),(476,p 0x2e5294)] ?_
  decide +kernel

theorem step44980 : Forces 13 101 9 [2,1,0,7,0,0,6,5,8,0,0,4] [] Required := by
  refine priced 9997 [(91,p 0x659314918a40c51caa239482c518828c2),(757,p 0x659314916a40a51c9a239482c518828c2),(31,p 0x32c96a48a52099e294824418820c2),(333,p 0x32c94a48a52099e294824418820c2),(30,p 0x32c94a48a520896294824418820c2)] ?_
  decide +kernel

theorem step44981 : Forces 13 101 9 [2,1,0,7,0,0,6,5,0,8,0,4] [] Required := by
  refine priced 9999 [(769,p 0x64c5a8c98940a49c9a241482c518828c2),(513,p 0x3262d45494a089a294824418820c2),(256,p 0xb5ac318c)] ?_
  decide +kernel

theorem step92711 : Forces 13 101 10 [2,1,0,7,0,0,6,5,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step92712 : Forces 13 101 10 [2,1,9,7,0,0,6,5,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step92713 : Forces 13 101 10 [2,1,0,7,9,0,6,5,0,0,8,4] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(277,p 0x1964b4a0524e44831439882c518828c2),(278,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step92714 : Forces 13 101 10 [2,1,0,7,0,9,6,5,0,0,8,4] [] Required := by
  refine priced 10000 [(435,p 0x1964c4a05a4e292622414834618828c2),(869,p 0xcaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step92715 : Forces 13 101 10 [2,1,0,7,0,0,6,5,9,0,8,4] [] Required := by
  refine priced 10002 [(794,p 0x19314916a40a51c9a239482c518828c2),(317,p 0xc98a48a52099e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step155842 : Forces 13 101 11 [2,1,0,7,0,0,6,5,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step155843 : Forces 13 101 11 [2,1,10,7,0,0,6,5,0,9,8,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step155844 : Forces 13 101 11 [2,1,0,7,10,0,6,5,0,9,8,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step155845 : Forces 13 101 11 [2,1,0,7,0,10,6,5,0,9,8,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step155846 : Forces 13 101 11 [2,1,0,7,0,0,6,5,10,9,8,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step92716 : Forces 13 101 10 [2,1,0,7,0,0,6,5,0,9,8,4] [] Required := by
  refine splitGap ?_ step155842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155843⟩, True.intro⟩, step155844⟩, step155845⟩, True.intro⟩, True.intro⟩, step155846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44982 : Forces 13 101 9 [2,1,0,7,0,0,6,5,0,0,8,4] [] Required := by
  refine splitGap ?_ step92711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92712⟩, True.intro⟩, step92713⟩, step92714⟩, True.intro⟩, True.intro⟩, step92715⟩, step92716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19930 : Forces 13 101 8 [2,1,0,7,0,0,6,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step44976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44977⟩, True.intro⟩, step44978⟩, step44979⟩, True.intro⟩, True.intro⟩, step44980⟩, step44981⟩, step44982⟩, True.intro⟩
  decide +kernel

theorem step44983 : Forces 13 101 9 [2,1,0,0,7,0,6,5,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step44984 : Forces 13 101 9 [2,1,8,0,7,0,6,5,0,0,0,4] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step44985 : Forces 13 101 9 [2,1,0,8,7,0,6,5,0,0,0,4] [] Required := by
  refine priced 10001 [(556,p 0x65964c4a0524e4c831441882c518828c2),(555,p 0x65964a4a04a4e44831439882c518828c2),(556,p 0x2e5294)] ?_
  decide +kernel

theorem step44986 : Forces 13 101 9 [2,1,0,0,7,8,6,5,0,0,0,4] [] Required := by
  refine priced 10006 [(90,p 0x65964c4a0624e312616929334618830c2),(451,p 0x65964c4a0524e292612929134618830c2),(1171,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step44987 : Forces 13 101 9 [2,1,0,0,7,0,6,5,8,0,0,4] [] Required := by
  refine priced 9996 [(345,p 0x659314918a40b51c992628f2c518828c2),(345,p 0x659314916a40a51c992628f2c518828c2),(344,p 0x659314916a40a51c992628d2c518828c2),(345,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step92717 : Forces 13 101 10 [2,1,0,0,7,0,6,5,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92718 : Forces 13 101 10 [2,1,9,0,7,0,6,5,0,8,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d45ca4a0524e44831468a41852082902),(2,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step92719 : Forces 13 101 10 [2,1,0,9,7,0,6,5,0,8,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step92720 : Forces 13 101 10 [2,1,0,0,7,9,6,5,0,8,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92721 : Forces 13 101 10 [2,1,0,0,7,0,6,5,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step155847 : Forces 13 101 11 [2,1,0,0,7,0,6,5,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155848 : Forces 13 101 11 [2,1,10,0,7,0,6,5,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155849 : Forces 13 101 11 [2,1,0,10,7,0,6,5,0,8,9,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step155850 : Forces 13 101 11 [2,1,0,0,7,10,6,5,0,8,9,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step155851 : Forces 13 101 11 [2,1,0,0,7,0,6,5,10,8,9,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step92722 : Forces 13 101 10 [2,1,0,0,7,0,6,5,0,8,9,4] [] Required := by
  refine splitGap ?_ step155847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155848⟩, step155849⟩, True.intro⟩, step155850⟩, True.intro⟩, True.intro⟩, step155851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44988 : Forces 13 101 9 [2,1,0,0,7,0,6,5,0,8,0,4] [] Required := by
  refine splitGap ?_ step92717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92718⟩, step92719⟩, True.intro⟩, step92720⟩, True.intro⟩, True.intro⟩, step92721⟩, True.intro⟩, step92722⟩, True.intro⟩
  decide +kernel

theorem step92723 : Forces 13 101 10 [2,1,0,0,7,0,6,5,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92724 : Forces 13 101 10 [2,1,9,0,7,0,6,5,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step92725 : Forces 13 101 10 [2,1,0,9,7,0,6,5,0,0,8,4] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(277,p 0x1964b4a0524e44831439882c518828c2),(278,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step92726 : Forces 13 101 10 [2,1,0,0,7,9,6,5,0,0,8,4] [] Required := by
  refine priced 9997 [(133,p 0x1964c4a0624e29261292913c718838c2),(267,p 0x1964c4a0624e292612929134618830c2),(133,p 0x1964c4a05a4e292612929134618830c2),(1067,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step92727 : Forces 13 101 10 [2,1,0,0,7,0,6,5,9,0,8,4] [] Required := by
  refine priced 9999 [(635,p 0x19314918a40b51c992628f2c518828c2),(317,p 0x19314916a40a51c990628f2c518828c2),(159,p 0xa52878c62891c318818c2),(318,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step155852 : Forces 13 101 11 [2,1,0,0,7,0,6,5,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155853 : Forces 13 101 11 [2,1,10,0,7,0,6,5,0,9,8,4] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step155854 : Forces 13 101 11 [2,1,0,10,7,0,6,5,0,9,8,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step155855 : Forces 13 101 11 [2,1,0,0,7,10,6,5,0,9,8,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step155856 : Forces 13 101 11 [2,1,0,0,7,0,6,5,10,9,8,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step92728 : Forces 13 101 10 [2,1,0,0,7,0,6,5,0,9,8,4] [] Required := by
  refine splitGap ?_ step155852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155853⟩, step155854⟩, True.intro⟩, step155855⟩, True.intro⟩, True.intro⟩, step155856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44989 : Forces 13 101 9 [2,1,0,0,7,0,6,5,0,0,8,4] [] Required := by
  refine splitGap ?_ step92723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92724⟩, step92725⟩, True.intro⟩, step92726⟩, True.intro⟩, True.intro⟩, step92727⟩, step92728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19931 : Forces 13 101 8 [2,1,0,0,7,0,6,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step44983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44984⟩, step44985⟩, True.intro⟩, step44986⟩, True.intro⟩, True.intro⟩, step44987⟩, step44988⟩, step44989⟩, True.intro⟩
  decide +kernel

theorem step19932 : Forces 13 101 8 [2,1,0,0,0,7,6,5,0,0,0,4] [] Required := by
  refine priced 9999 [(123,p 0xcb2c98940b49c524c4d134618830c2),(741,p 0xcb2b94940949c4a4c44d24418820c2),(371,p 0x65954a4a04a4e3cd24418820c2),(617,p 0x32ca64a5034b1c318818c2),(370,p 0x5ca5282108)] ?_
  decide +kernel

theorem step19933 : Forces 13 101 8 [2,1,0,0,0,0,6,5,7,0,0,4] [] Required := by
  refine priced 10000 [(180,p 0xcb26292314816a3954cf2c518828c2),(541,p 0x659314918a41344f2c518828c2),(180,p 0x659314918a41344d2c518828c2),(180,p 0x6592d4914a4133cb24418820c2),(90,p 0xc94a5112c91c318818c2),(180,p 0xc94a50f2c91c318818c2)] ?_
  decide +kernel

theorem step44990 : Forces 13 101 9 [2,1,0,0,0,0,6,5,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step44991 : Forces 13 101 9 [2,1,8,0,0,0,6,5,0,7,0,4] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step44992 : Forces 13 101 9 [2,1,0,8,0,0,6,5,0,7,0,4] [] Required := by
  refine priced 10001 [(667,p 0x64c5a8c98940a49c9a241482c518828c2),(333,p 0x64c5a8a94940949c89e314824418820c2),(333,p 0x3262d45494a089a294824418820c2)] ?_
  decide +kernel

theorem step92729 : Forces 13 101 10 [2,1,0,0,8,0,6,5,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92730 : Forces 13 101 10 [2,1,9,0,8,0,6,5,0,7,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d45ca4a0524e44831468a41852082902),(2,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step92731 : Forces 13 101 10 [2,1,0,9,8,0,6,5,0,7,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step92732 : Forces 13 101 10 [2,1,0,0,8,9,6,5,0,7,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92733 : Forces 13 101 10 [2,1,0,0,8,0,6,5,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step155857 : Forces 13 101 11 [2,1,0,0,8,0,6,5,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155858 : Forces 13 101 11 [2,1,10,0,8,0,6,5,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155859 : Forces 13 101 11 [2,1,0,10,8,0,6,5,0,7,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step155860 : Forces 13 101 11 [2,1,0,0,8,10,6,5,0,7,9,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step155861 : Forces 13 101 11 [2,1,0,0,8,0,6,5,10,7,9,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step92734 : Forces 13 101 10 [2,1,0,0,8,0,6,5,0,7,9,4] [] Required := by
  refine splitGap ?_ step155857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155858⟩, step155859⟩, True.intro⟩, step155860⟩, True.intro⟩, True.intro⟩, step155861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44993 : Forces 13 101 9 [2,1,0,0,8,0,6,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step92729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92730⟩, step92731⟩, True.intro⟩, step92732⟩, True.intro⟩, True.intro⟩, step92733⟩, True.intro⟩, step92734⟩, True.intro⟩
  decide +kernel

theorem step44994 : Forces 13 101 9 [2,1,0,0,0,8,6,5,0,7,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d45ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step44995 : Forces 13 101 9 [2,1,0,0,0,0,6,5,8,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step92735 : Forces 13 101 10 [2,1,0,0,0,0,6,5,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step92736 : Forces 13 101 10 [2,1,9,0,0,0,6,5,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step155862 : Forces 13 101 11 [2,1,0,9,0,0,6,5,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step155863 : Forces 13 101 11 [2,1,10,9,0,0,6,5,0,7,8,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step155864 : Forces 13 101 11 [2,1,0,9,10,0,6,5,0,7,8,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step395897 : Forces 13 101 14 [2,1,0,9,0,10,6,5,0,7,8,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step395898 : Forces 13 101 14 [2,1,13,9,0,10,6,5,0,7,8,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step429050 : Forces 13 101 15 [2,1,0,9,13,10,6,5,0,7,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429051 : Forces 13 101 15 [2,1,14,9,13,10,6,5,0,7,8,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429052 : Forces 13 101 15 [2,1,0,9,13,10,6,5,14,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step395899 : Forces 13 101 14 [2,1,0,9,13,10,6,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step429050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395900 : Forces 13 101 14 [2,1,0,9,0,10,6,5,13,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step333096 : Forces 13 101 13 [2,1,0,9,0,10,6,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step395897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395898⟩, True.intro⟩, step395899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237659 : Forces 13 101 12 [2,1,0,9,0,10,6,5,0,7,8,4] [] Required := by
  refine advance 10 12 ?_ step333096
  decide +kernel

theorem step155865 : Forces 13 101 11 [2,1,0,9,0,10,6,5,0,7,8,4] [] Required := by
  refine advance 6 8 ?_ step237659
  decide +kernel

theorem step155866 : Forces 13 101 11 [2,1,0,9,0,0,6,5,10,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step92737 : Forces 13 101 10 [2,1,0,9,0,0,6,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step155862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155863⟩, True.intro⟩, step155864⟩, step155865⟩, True.intro⟩, True.intro⟩, step155866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155867 : Forces 13 101 11 [2,1,0,0,9,0,6,5,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155868 : Forces 13 101 11 [2,1,10,0,9,0,6,5,0,7,8,4] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step155869 : Forces 13 101 11 [2,1,0,10,9,0,6,5,0,7,8,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step155870 : Forces 13 101 11 [2,1,0,0,9,10,6,5,0,7,8,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step155871 : Forces 13 101 11 [2,1,0,0,9,0,6,5,10,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step92738 : Forces 13 101 10 [2,1,0,0,9,0,6,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step155867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155868⟩, step155869⟩, True.intro⟩, step155870⟩, True.intro⟩, True.intro⟩, step155871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92739 : Forces 13 101 10 [2,1,0,0,0,9,6,5,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step92740 : Forces 13 101 10 [2,1,0,0,0,0,6,5,9,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step44996 : Forces 13 101 9 [2,1,0,0,0,0,6,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step92735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92736⟩, step92737⟩, step92738⟩, step92739⟩, True.intro⟩, True.intro⟩, step92740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19934 : Forces 13 101 8 [2,1,0,0,0,0,6,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step44990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44991⟩, step44992⟩, step44993⟩, step44994⟩, True.intro⟩, True.intro⟩, step44995⟩, True.intro⟩, step44996⟩, True.intro⟩
  decide +kernel

theorem step19935 : Forces 13 101 8 [2,1,0,0,0,0,6,5,0,0,7,4] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step9016 : Forces 13 101 7 [2,1,0,0,0,0,6,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step19928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19929⟩, step19930⟩, step19931⟩, step19932⟩, True.intro⟩, True.intro⟩, step19933⟩, step19934⟩, step19935⟩, True.intro⟩
  decide +kernel

theorem step9017 : Forces 13 101 7 [2,1,0,0,0,0,0,5,6,0,0,4] [] Required := by
  refine priced 10001 [(119,p 0x1964c52462906554d334618830c2),(60,p 0x1964c52462905534cf34618830c2),(758,p 0x1964c524629055344d2c518828c2),(90,p 0xcae52924d134b24418820c2),(163,p 0x62d63cd2c91c318818c2),(730,p 0xb5ac318c)] ?_
  decide +kernel

theorem step19936 : Forces 13 101 8 [2,1,0,0,0,0,0,5,0,6,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step19937 : Forces 13 101 8 [2,1,7,0,0,0,0,5,0,6,0,4] [] Required := by
  refine priced 10002 [(667,p 0xc98b51931282a9a268c41862082902),(444,p 0xc98b51729282289a58841842082102),(445,p 0x325ad42529226962108),(444,p 0xb5ac89a294a),(444,p 0xb5ac79a294a),(223,p 0xb5ac318c)] ?_
  decide +kernel

theorem step44997 : Forces 13 101 9 [2,1,0,7,0,0,0,5,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step44998 : Forces 13 101 9 [2,1,8,7,0,0,0,5,0,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134d11ca40a51852882942),(1,p 0xc98b51925282689e3148),(1,p 0xc98b51325282279a2948)] ?_
  decide +kernel

theorem step44999 : Forces 13 101 9 [2,1,0,7,8,0,0,5,0,6,0,4] [] Required := by
  refine priced 9997 [(476,p 0x64c5a8c9894154c8314418834618830c2),(476,p 0x64c5a8c98941544831439882c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step92741 : Forces 13 101 10 [2,1,0,7,0,8,0,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92742 : Forces 13 101 10 [2,1,9,7,0,8,0,5,0,6,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0b94731320a41051862883142),(104,p 0x3262d464c4a0b9473131ca40e51862883142),(48,p 0x3262d464c4a0b9473111ca40e51862883142),(19,p 0x3262d464c4a0b9073111ca40e51852882942),(200,p 0x3262d464c4a0b90731118a40c51852882942),(200,p 0x3262d464c4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0890730f18a40a51852882942),(57,p 0xc98b5192d282241cc3c52902946),(38,p 0xc98b51929282241cc3c52902946),(19,p 0xc98b51529282241cc3452902946),(915,p 0x64c5a85252447398314a)] ?_
  decide +kernel

theorem step92743 : Forces 13 101 10 [2,1,0,7,9,8,0,5,0,6,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step92744 : Forces 13 101 10 [2,1,0,7,0,8,9,5,0,6,0,4] [] Required := by
  refine priced 10003 [(533,p 0x3262d464c4a05a4e292622414834618830c2),(134,p 0x3262d464c4a0524e25262239482c518828c2),(400,p 0xc98b51529281a294824418820c2)] ?_
  decide +kernel

theorem step92745 : Forces 13 101 10 [2,1,0,7,0,8,0,5,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155872 : Forces 13 101 11 [2,1,0,7,0,8,0,5,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155873 : Forces 13 101 11 [2,1,10,7,0,8,0,5,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155874 : Forces 13 101 11 [2,1,0,7,10,8,0,5,0,6,9,4] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155875 : Forces 13 101 11 [2,1,0,7,0,8,10,5,0,6,9,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step155876 : Forces 13 101 11 [2,1,0,7,0,8,0,5,10,6,9,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step92746 : Forces 13 101 10 [2,1,0,7,0,8,0,5,0,6,9,4] [] Required := by
  refine splitGap ?_ step155872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155873⟩, True.intro⟩, step155874⟩, True.intro⟩, step155875⟩, True.intro⟩, step155876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45000 : Forces 13 101 9 [2,1,0,7,0,8,0,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step92741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92742⟩, True.intro⟩, step92743⟩, True.intro⟩, step92744⟩, True.intro⟩, step92745⟩, True.intro⟩, step92746⟩, True.intro⟩
  decide +kernel

theorem step92747 : Forces 13 101 10 [2,1,0,7,0,0,8,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step92748 : Forces 13 101 10 [2,1,9,7,0,0,8,5,0,6,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e55320a41051862883142),(104,p 0x3262d464c4a05a4e5531ca40e51862883142),(48,p 0x3262d464c4a05a4e5511ca40e51862883142),(19,p 0x3262d464c4a05a4e4511ca40e51852882942),(200,p 0x3262d464c4a05a4e45118a40c51852882942),(200,p 0x3262d464c4a0524e45118a40c51852882942),(19,p 0x3262d464b4a0524e45118a40c51852882942),(19,p 0x19316a325a5044f18a40a51852882942),(57,p 0x64c5a8c9694113c52902946),(38,p 0x64c5a8c9494113c52902946),(19,p 0x64c5a8a9494113452902946),(915,p 0x3262d429291e314a)] ?_
  decide +kernel

theorem step92749 : Forces 13 101 10 [2,1,0,7,9,0,8,5,0,6,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step92750 : Forces 13 101 10 [2,1,0,7,0,9,8,5,0,6,0,4] [] Required := by
  refine priced 10003 [(533,p 0x3262d464c4a05a4e292622414834618830c2),(134,p 0x3262d464c4a0524e25262239482c518828c2),(400,p 0xc98b51529281a294824418820c2)] ?_
  decide +kernel

theorem step92751 : Forces 13 101 10 [2,1,0,7,0,0,8,5,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step92752 : Forces 13 101 10 [2,1,0,7,0,0,8,5,0,6,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step45001 : Forces 13 101 9 [2,1,0,7,0,0,8,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step92747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92748⟩, True.intro⟩, step92749⟩, step92750⟩, True.intro⟩, True.intro⟩, step92751⟩, True.intro⟩, step92752⟩, True.intro⟩
  decide +kernel

theorem step45002 : Forces 13 101 9 [2,1,0,7,0,0,0,5,8,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step92753 : Forces 13 101 10 [2,1,0,7,0,0,0,5,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step92754 : Forces 13 101 10 [2,1,9,7,0,0,0,5,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step92755 : Forces 13 101 10 [2,1,0,7,9,0,0,5,0,6,8,4] [] Required := by
  refine priced 10002 [(175,p 0xc9894154c8314418834618830c2),(351,p 0xc9894154c831441882c518828c2),(527,p 0xc96941344831439882c518828c2)] ?_
  decide +kernel

theorem step155877 : Forces 13 101 11 [2,1,0,7,0,9,0,5,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155878 : Forces 13 101 11 [2,1,10,7,0,9,0,5,0,6,8,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step155879 : Forces 13 101 11 [2,1,0,7,10,9,0,5,0,6,8,4] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step237660 : Forces 13 101 12 [2,1,0,7,0,9,10,5,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step237661 : Forces 13 101 12 [2,1,11,7,0,9,10,5,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step237662 : Forces 13 101 12 [2,1,0,7,11,9,10,5,0,6,8,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step237663 : Forces 13 101 12 [2,1,0,7,0,9,10,5,11,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step155880 : Forces 13 101 11 [2,1,0,7,0,9,10,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step237660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237661⟩, True.intro⟩, step237662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155881 : Forces 13 101 11 [2,1,0,7,0,9,0,5,10,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92756 : Forces 13 101 10 [2,1,0,7,0,9,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step155877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155878⟩, True.intro⟩, step155879⟩, True.intro⟩, step155880⟩, True.intro⟩, step155881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92757 : Forces 13 101 10 [2,1,0,7,0,0,9,5,0,6,8,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step92758 : Forces 13 101 10 [2,1,0,7,0,0,0,5,9,6,8,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step45003 : Forces 13 101 9 [2,1,0,7,0,0,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step92753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92754⟩, True.intro⟩, step92755⟩, step92756⟩, step92757⟩, True.intro⟩, step92758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19938 : Forces 13 101 8 [2,1,0,7,0,0,0,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step44997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44998⟩, True.intro⟩, step44999⟩, step45000⟩, step45001⟩, True.intro⟩, step45002⟩, True.intro⟩, step45003⟩, True.intro⟩
  decide +kernel

theorem step45004 : Forces 13 101 9 [2,1,0,0,7,0,0,5,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step45005 : Forces 13 101 9 [2,1,8,0,7,0,0,5,0,6,0,4] [] Required := by
  refine priced 10003 [(625,p 0x64c5a8c9894154c831468a41852082902),(417,p 0x64c5a8b94941344831468a41852082902),(625,p 0x192d6a12948f3463142108),(833,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step45006 : Forces 13 101 9 [2,1,0,8,7,0,0,5,0,6,0,4] [] Required := by
  refine priced 9997 [(476,p 0x64c5a8c9894154c8314418834618830c2),(476,p 0x64c5a8c98941544831439882c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step92759 : Forces 13 101 10 [2,1,0,0,7,8,0,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step92760 : Forces 13 101 10 [2,1,9,0,7,8,0,5,0,6,0,4] [] Required := by
  refine priced 10000 [(714,p 0x3262d464c4a0a92730839478c41862083102),(715,p 0x19316a2a4a504473982108),(714,p 0xb5ac39ce),(714,p 0x5ad6)] ?_
  decide +kernel

theorem step92761 : Forces 13 101 10 [2,1,0,9,7,8,0,5,0,6,0,4] [] Required := by
  refine priced 13 [(1,p 0x3262d464c4a0a94730939441c834618830c2)] ?_
  decide +kernel

theorem step92762 : Forces 13 101 10 [2,1,0,0,7,8,9,5,0,6,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92763 : Forces 13 101 10 [2,1,0,0,7,8,0,5,9,6,0,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step92764 : Forces 13 101 10 [2,1,0,0,7,8,0,5,0,6,9,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step45007 : Forces 13 101 9 [2,1,0,0,7,8,0,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step92759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92760⟩, step92761⟩, True.intro⟩, True.intro⟩, step92762⟩, True.intro⟩, step92763⟩, True.intro⟩, step92764⟩, True.intro⟩
  decide +kernel

theorem step92765 : Forces 13 101 10 [2,1,0,0,7,0,8,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92766 : Forces 13 101 10 [2,1,9,0,7,0,8,5,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d45ca4a0524e44831468a41852082902),(2,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step92767 : Forces 13 101 10 [2,1,0,9,7,0,8,5,0,6,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step92768 : Forces 13 101 10 [2,1,0,0,7,9,8,5,0,6,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92769 : Forces 13 101 10 [2,1,0,0,7,0,8,5,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step92770 : Forces 13 101 10 [2,1,0,0,7,0,8,5,0,6,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step45008 : Forces 13 101 9 [2,1,0,0,7,0,8,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step92765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92766⟩, step92767⟩, True.intro⟩, step92768⟩, True.intro⟩, True.intro⟩, step92769⟩, True.intro⟩, step92770⟩, True.intro⟩
  decide +kernel

theorem step45009 : Forces 13 101 9 [2,1,0,0,7,0,0,5,8,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step92771 : Forces 13 101 10 [2,1,0,0,7,0,0,5,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step92772 : Forces 13 101 10 [2,1,9,0,7,0,0,5,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step92773 : Forces 13 101 10 [2,1,0,9,7,0,0,5,0,6,8,4] [] Required := by
  refine priced 10002 [(175,p 0xc9894154c8314418834618830c2),(351,p 0xc9894154c831441882c518828c2),(527,p 0xc96941344831439882c518828c2)] ?_
  decide +kernel

theorem step155882 : Forces 13 101 11 [2,1,0,0,7,9,0,5,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155883 : Forces 13 101 11 [2,1,10,0,7,9,0,5,0,6,8,4] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step155884 : Forces 13 101 11 [2,1,0,10,7,9,0,5,0,6,8,4] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step237664 : Forces 13 101 12 [2,1,0,0,7,9,10,5,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step237665 : Forces 13 101 12 [2,1,11,0,7,9,10,5,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step237666 : Forces 13 101 12 [2,1,0,11,7,9,10,5,0,6,8,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step237667 : Forces 13 101 12 [2,1,0,0,7,9,10,5,11,6,8,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step155885 : Forces 13 101 11 [2,1,0,0,7,9,10,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step237664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237665⟩, step237666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155886 : Forces 13 101 11 [2,1,0,0,7,9,0,5,10,6,8,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step92774 : Forces 13 101 10 [2,1,0,0,7,9,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step155882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155883⟩, step155884⟩, True.intro⟩, True.intro⟩, step155885⟩, True.intro⟩, step155886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92775 : Forces 13 101 10 [2,1,0,0,7,0,9,5,0,6,8,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step92776 : Forces 13 101 10 [2,1,0,0,7,0,0,5,9,6,8,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step45010 : Forces 13 101 9 [2,1,0,0,7,0,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step92771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92772⟩, step92773⟩, True.intro⟩, step92774⟩, step92775⟩, True.intro⟩, step92776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19939 : Forces 13 101 8 [2,1,0,0,7,0,0,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step45004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45005⟩, step45006⟩, True.intro⟩, step45007⟩, step45008⟩, True.intro⟩, step45009⟩, True.intro⟩, step45010⟩, True.intro⟩
  decide +kernel

end Pure13L101
