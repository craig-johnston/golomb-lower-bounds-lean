import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10909 : Forces 13 101 8 [1,2,0,0,0,0,6,5,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19659312812939344f2c518828c2),(1,p 0x1965925281293913cd24418820c2),(1,p 0xcb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step10910 : Forces 13 101 8 [1,2,7,0,0,0,6,5,0,0,0,4] [] Required := by
  refine priced 10000 [(290,p 0xcb2c96940a49c8a258a41852082902),(72,p 0xcb2a94940949c8a258a41852082902),(725,p 0xcb2a94940949c8a258841842082102),(290,p 0xcb2a94940949c89e58841842082102),(72,p 0xcb2a92940949c89e58841842082102),(1667,p 0x195494a46962108)] ?_
  decide +kernel

theorem step24006 : Forces 13 101 9 [1,2,0,7,0,0,6,5,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step24007 : Forces 13 101 9 [1,2,8,7,0,0,6,5,0,0,0,4] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step24008 : Forces 13 101 9 [1,2,0,7,8,0,6,5,0,0,0,4] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0524e4c831441882c518828c2),(186,p 0x65964b4a0524e4c831441882c518828c2),(370,p 0x65964b4a04a4e4c831439882c518828c2),(185,p 0x6595494a04a4e44731431882c518828c2),(926,p 0x2e5294)] ?_
  decide +kernel

theorem step24009 : Forces 13 101 9 [1,2,0,7,0,8,6,5,0,0,0,4] [] Required := by
  refine priced 10000 [(217,p 0x65964c4a05a4e292622414834618830c2),(218,p 0x65964c4a05a4e292622414834518828c2),(869,p 0x32caa525025271e314824418820c2),(435,p 0x2e5294)] ?_
  decide +kernel

theorem step24010 : Forces 13 101 9 [1,2,0,7,0,0,6,5,8,0,0,4] [] Required := by
  refine priced 9999 [(909,p 0x659314918a40a51c9a239482c518828c2),(121,p 0x32c96a48a52099a294824418820c2),(182,p 0x64a52889a294824418820c2),(485,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53718 : Forces 13 101 10 [1,2,0,7,0,0,6,5,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step53719 : Forces 13 101 10 [1,2,9,7,0,0,6,5,0,8,0,4] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step53720 : Forces 13 101 10 [1,2,0,7,9,0,6,5,0,8,0,4] [] Required := by
  refine priced 10001 [(159,p 0x3262d464c4a0624e54931441882c518828c2),(952,p 0x3262d464a4a0524e44831439882c518828c2),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53721 : Forces 13 101 10 [1,2,0,7,0,9,6,5,0,8,0,4] [] Required := by
  refine priced 10002 [(476,p 0x3262d464c4a0524e25262241482c518828c2),(953,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53722 : Forces 13 101 10 [1,2,0,7,0,0,6,5,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step104698 : Forces 13 101 11 [1,2,0,7,0,0,6,5,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step104699 : Forces 13 101 11 [1,2,10,7,0,0,6,5,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step104700 : Forces 13 101 11 [1,2,0,7,10,0,6,5,0,8,9,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104701 : Forces 13 101 11 [1,2,0,7,0,10,6,5,0,8,9,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104702 : Forces 13 101 11 [1,2,0,7,0,0,6,5,10,8,9,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step53723 : Forces 13 101 10 [1,2,0,7,0,0,6,5,0,8,9,4] [] Required := by
  refine splitGap ?_ step104698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104699⟩, True.intro⟩, step104700⟩, step104701⟩, True.intro⟩, True.intro⟩, step104702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24011 : Forces 13 101 9 [1,2,0,7,0,0,6,5,0,8,0,4] [] Required := by
  refine splitGap ?_ step53718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53719⟩, True.intro⟩, step53720⟩, step53721⟩, True.intro⟩, True.intro⟩, step53722⟩, True.intro⟩, step53723⟩, True.intro⟩
  decide +kernel

theorem step53724 : Forces 13 101 10 [1,2,0,7,0,0,6,5,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step53725 : Forces 13 101 10 [1,2,9,7,0,0,6,5,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step53726 : Forces 13 101 10 [1,2,0,7,9,0,6,5,0,0,8,4] [] Required := by
  refine priced 10000 [(769,p 0x1964b4a0524e4c831441882c518828c2),(86,p 0x1964b4a0524e44831431882c518828c2),(171,p 0x195ca4a04a4e44831431882c518828c2),(85,p 0x195ca4a04a4e44731431882c518828c2)] ?_
  decide +kernel

theorem step104703 : Forces 13 101 11 [1,2,0,7,0,9,6,5,0,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step104704 : Forces 13 101 11 [1,2,10,7,0,9,6,5,0,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104705 : Forces 13 101 11 [1,2,0,7,10,9,6,5,0,0,8,4] [] Required := by
  refine priced 16 [(1,p 0x659312816938a4984a4a34618830c2),(1,p 0xca64a5024318818c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step104706 : Forces 13 101 11 [1,2,0,7,0,9,6,5,10,0,8,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step350803 : Forces 13 101 14 [1,2,0,7,0,9,6,5,0,10,8,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350804 : Forces 13 101 14 [1,2,13,7,0,9,6,5,0,10,8,4] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step350805 : Forces 13 101 14 [1,2,0,7,13,9,6,5,0,10,8,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step350806 : Forces 13 101 14 [1,2,0,7,0,9,6,5,13,10,8,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step257890 : Forces 13 101 13 [1,2,0,7,0,9,6,5,0,10,8,4] [] Required := by
  refine splitGap ?_ step350803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350804⟩, True.intro⟩, step350805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170223 : Forces 13 101 12 [1,2,0,7,0,9,6,5,0,10,8,4] [] Required := by
  refine advance 10 12 ?_ step257890
  decide +kernel

theorem step104707 : Forces 13 101 11 [1,2,0,7,0,9,6,5,0,10,8,4] [] Required := by
  refine advance 6 8 ?_ step170223
  decide +kernel

theorem step53727 : Forces 13 101 10 [1,2,0,7,0,9,6,5,0,0,8,4] [] Required := by
  refine splitGap ?_ step104703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104704⟩, True.intro⟩, step104705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104706⟩, step104707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53728 : Forces 13 101 10 [1,2,0,7,0,0,6,5,9,0,8,4] [] Required := by
  refine priced 33 [(3,p 0x19314918a40a51c9a239482c518828c2),(1,p 0x5ca52489a294824418820c2)] ?_
  decide +kernel

theorem step104708 : Forces 13 101 11 [1,2,0,7,0,0,6,5,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step104709 : Forces 13 101 11 [1,2,10,7,0,0,6,5,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104710 : Forces 13 101 11 [1,2,0,7,10,0,6,5,0,9,8,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104711 : Forces 13 101 11 [1,2,0,7,0,10,6,5,0,9,8,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104712 : Forces 13 101 11 [1,2,0,7,0,0,6,5,10,9,8,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step53729 : Forces 13 101 10 [1,2,0,7,0,0,6,5,0,9,8,4] [] Required := by
  refine splitGap ?_ step104708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104709⟩, True.intro⟩, step104710⟩, step104711⟩, True.intro⟩, True.intro⟩, step104712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24012 : Forces 13 101 9 [1,2,0,7,0,0,6,5,0,0,8,4] [] Required := by
  refine splitGap ?_ step53724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53725⟩, True.intro⟩, step53726⟩, step53727⟩, True.intro⟩, True.intro⟩, step53728⟩, step53729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10911 : Forces 13 101 8 [1,2,0,7,0,0,6,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step24006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24007⟩, True.intro⟩, step24008⟩, step24009⟩, True.intro⟩, True.intro⟩, step24010⟩, step24011⟩, step24012⟩, True.intro⟩
  decide +kernel

theorem step24013 : Forces 13 101 9 [1,2,0,0,7,0,6,5,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step24014 : Forces 13 101 9 [1,2,8,0,7,0,6,5,0,0,0,4] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step24015 : Forces 13 101 9 [1,2,0,8,7,0,6,5,0,0,0,4] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0524e4c831441882c518828c2),(186,p 0x65964b4a0524e4c831441882c518828c2),(370,p 0x65964b4a04a4e4c831439882c518828c2),(185,p 0x6595494a04a4e44731431882c518828c2),(926,p 0x2e5294)] ?_
  decide +kernel

theorem step24016 : Forces 13 101 9 [1,2,0,0,7,8,6,5,0,0,0,4] [] Required := by
  refine priced 10002 [(152,p 0x65964c4a0624e312616929344818840c2),(101,p 0x65964c4a0624e2d2614929344818840c2),(151,p 0x65964c4a0624e2d2614929334618830c2),(1212,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step24017 : Forces 13 101 9 [1,2,0,0,7,0,6,5,8,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x659314916a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step53730 : Forces 13 101 10 [1,2,0,0,7,0,6,5,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step53731 : Forces 13 101 10 [1,2,9,0,7,0,6,5,0,8,0,4] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step53732 : Forces 13 101 10 [1,2,0,9,7,0,6,5,0,8,0,4] [] Required := by
  refine priced 10001 [(159,p 0x3262d464c4a0624e54931441882c518828c2),(952,p 0x3262d464a4a0524e44831439882c518828c2),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53733 : Forces 13 101 10 [1,2,0,0,7,9,6,5,0,8,0,4] [] Required := by
  refine priced 9997 [(526,p 0x3262d464c4a05a4e29261292913c618830c2),(527,p 0x64c5a8a92940b1c318818c2),(526,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53734 : Forces 13 101 10 [1,2,0,0,7,0,6,5,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step104713 : Forces 13 101 11 [1,2,0,0,7,0,6,5,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step104714 : Forces 13 101 11 [1,2,10,0,7,0,6,5,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step104715 : Forces 13 101 11 [1,2,0,10,7,0,6,5,0,8,9,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104716 : Forces 13 101 11 [1,2,0,0,7,10,6,5,0,8,9,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104717 : Forces 13 101 11 [1,2,0,0,7,0,6,5,10,8,9,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step53735 : Forces 13 101 10 [1,2,0,0,7,0,6,5,0,8,9,4] [] Required := by
  refine splitGap ?_ step104713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104714⟩, step104715⟩, True.intro⟩, step104716⟩, True.intro⟩, True.intro⟩, step104717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24018 : Forces 13 101 9 [1,2,0,0,7,0,6,5,0,8,0,4] [] Required := by
  refine splitGap ?_ step53730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53731⟩, step53732⟩, True.intro⟩, step53733⟩, True.intro⟩, True.intro⟩, step53734⟩, True.intro⟩, step53735⟩, True.intro⟩
  decide +kernel

theorem step53736 : Forces 13 101 10 [1,2,0,0,7,0,6,5,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step53737 : Forces 13 101 10 [1,2,9,0,7,0,6,5,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step53738 : Forces 13 101 10 [1,2,0,9,7,0,6,5,0,0,8,4] [] Required := by
  refine priced 10000 [(769,p 0x1964b4a0524e4c831441882c518828c2),(86,p 0x1964b4a0524e44831431882c518828c2),(171,p 0x195ca4a04a4e44831431882c518828c2),(85,p 0x195ca4a04a4e44731431882c518828c2)] ?_
  decide +kernel

theorem step53739 : Forces 13 101 10 [1,2,0,0,7,9,6,5,0,0,8,4] [] Required := by
  refine priced 10006 [(417,p 0x1964c4a0624e2d261492933c718838c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step53740 : Forces 13 101 10 [1,2,0,0,7,0,6,5,9,0,8,4] [] Required := by
  refine priced 9999 [(714,p 0x19314918a40b51c992628f2c518828c2),(238,p 0x19314916a40a51c992628f2c518828c2),(477,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step104718 : Forces 13 101 11 [1,2,0,0,7,0,6,5,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step104719 : Forces 13 101 11 [1,2,10,0,7,0,6,5,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104720 : Forces 13 101 11 [1,2,0,10,7,0,6,5,0,9,8,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104721 : Forces 13 101 11 [1,2,0,0,7,10,6,5,0,9,8,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104722 : Forces 13 101 11 [1,2,0,0,7,0,6,5,10,9,8,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step53741 : Forces 13 101 10 [1,2,0,0,7,0,6,5,0,9,8,4] [] Required := by
  refine splitGap ?_ step104718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104719⟩, step104720⟩, True.intro⟩, step104721⟩, True.intro⟩, True.intro⟩, step104722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24019 : Forces 13 101 9 [1,2,0,0,7,0,6,5,0,0,8,4] [] Required := by
  refine splitGap ?_ step53736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53737⟩, step53738⟩, True.intro⟩, step53739⟩, True.intro⟩, True.intro⟩, step53740⟩, step53741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10912 : Forces 13 101 8 [1,2,0,0,7,0,6,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step24013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24014⟩, step24015⟩, True.intro⟩, step24016⟩, True.intro⟩, True.intro⟩, step24017⟩, step24018⟩, step24019⟩, True.intro⟩
  decide +kernel

theorem step24020 : Forces 13 101 9 [1,2,0,0,0,7,6,5,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step24021 : Forces 13 101 9 [1,2,8,0,0,7,6,5,0,0,0,4] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step24022 : Forces 13 101 9 [1,2,0,8,0,7,6,5,0,0,0,4] [] Required := by
  refine priced 10000 [(217,p 0x65964c4a05a4e292622414834618830c2),(218,p 0x65964c4a05a4e292622414834518828c2),(869,p 0x32caa525025271e314824418820c2),(435,p 0x2e5294)] ?_
  decide +kernel

theorem step24023 : Forces 13 101 9 [1,2,0,0,8,7,6,5,0,0,0,4] [] Required := by
  refine priced 10002 [(152,p 0x65964c4a0624e312616929344818840c2),(101,p 0x65964c4a0624e2d2614929344818840c2),(151,p 0x65964c4a0624e2d2614929334618830c2),(1212,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step24024 : Forces 13 101 9 [1,2,0,0,0,7,6,5,8,0,0,4] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step53742 : Forces 13 101 10 [1,2,0,0,0,7,6,5,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step53743 : Forces 13 101 10 [1,2,9,0,0,7,6,5,0,8,0,4] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step53744 : Forces 13 101 10 [1,2,0,9,0,7,6,5,0,8,0,4] [] Required := by
  refine priced 10002 [(476,p 0x3262d464c4a0524e25262241482c518828c2),(953,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53745 : Forces 13 101 10 [1,2,0,0,9,7,6,5,0,8,0,4] [] Required := by
  refine priced 9997 [(526,p 0x3262d464c4a05a4e29261292913c618830c2),(527,p 0x64c5a8a92940b1c318818c2),(526,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53746 : Forces 13 101 10 [1,2,0,0,0,7,6,5,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step53747 : Forces 13 101 10 [1,2,0,0,0,7,6,5,0,8,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step24025 : Forces 13 101 9 [1,2,0,0,0,7,6,5,0,8,0,4] [] Required := by
  refine splitGap ?_ step53742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53743⟩, step53744⟩, step53745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53746⟩, True.intro⟩, step53747⟩, True.intro⟩
  decide +kernel

theorem step53748 : Forces 13 101 10 [1,2,0,0,0,7,6,5,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step53749 : Forces 13 101 10 [1,2,9,0,0,7,6,5,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step104723 : Forces 13 101 11 [1,2,0,9,0,7,6,5,0,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step104724 : Forces 13 101 11 [1,2,10,9,0,7,6,5,0,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104725 : Forces 13 101 11 [1,2,0,9,10,7,6,5,0,0,8,4] [] Required := by
  refine priced 16 [(1,p 0x659312816938a4984a4a34618830c2),(1,p 0xca64a5024318818c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step104726 : Forces 13 101 11 [1,2,0,9,0,7,6,5,10,0,8,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step104727 : Forces 13 101 11 [1,2,0,9,0,7,6,5,0,10,8,4] [] Required := by
  refine collision 5 8 9 11 18 ?_
  decide +kernel

theorem step53750 : Forces 13 101 10 [1,2,0,9,0,7,6,5,0,0,8,4] [] Required := by
  refine splitGap ?_ step104723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104724⟩, True.intro⟩, step104725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104726⟩, step104727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53751 : Forces 13 101 10 [1,2,0,0,9,7,6,5,0,0,8,4] [] Required := by
  refine priced 10006 [(417,p 0x1964c4a0624e2d261492933c718838c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step53752 : Forces 13 101 10 [1,2,0,0,0,7,6,5,9,0,8,4] [] Required := by
  refine priced 33 [(3,p 0x64c524529044f24418820c2),(1,p 0x64c524529044d24418820c2),(1,p 0x3252923cb24418820c2),(1,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step104728 : Forces 13 101 11 [1,2,0,0,0,7,6,5,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step104729 : Forces 13 101 11 [1,2,10,0,0,7,6,5,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step404768 : Forces 13 101 15 [1,2,0,10,0,7,6,5,0,9,8,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step404769 : Forces 13 101 15 [1,2,14,10,0,7,6,5,0,9,8,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step404770 : Forces 13 101 15 [1,2,0,10,14,7,6,5,0,9,8,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step404771 : Forces 13 101 15 [1,2,0,10,0,7,6,5,14,9,8,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step350807 : Forces 13 101 14 [1,2,0,10,0,7,6,5,0,9,8,4] [] Required := by
  refine splitGap ?_ step404768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404769⟩, True.intro⟩, step404770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257891 : Forces 13 101 13 [1,2,0,10,0,7,6,5,0,9,8,4] [] Required := by
  refine advance 5 7 ?_ step350807
  decide +kernel

theorem step170224 : Forces 13 101 12 [1,2,0,10,0,7,6,5,0,9,8,4] [] Required := by
  refine advance 10 12 ?_ step257891
  decide +kernel

theorem step104730 : Forces 13 101 11 [1,2,0,10,0,7,6,5,0,9,8,4] [] Required := by
  refine advance 6 8 ?_ step170224
  decide +kernel

theorem step104731 : Forces 13 101 11 [1,2,0,0,10,7,6,5,0,9,8,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step104732 : Forces 13 101 11 [1,2,0,0,0,7,6,5,10,9,8,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step53753 : Forces 13 101 10 [1,2,0,0,0,7,6,5,0,9,8,4] [] Required := by
  refine splitGap ?_ step104728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104729⟩, step104730⟩, step104731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24026 : Forces 13 101 9 [1,2,0,0,0,7,6,5,0,0,8,4] [] Required := by
  refine splitGap ?_ step53748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53749⟩, step53750⟩, step53751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53752⟩, step53753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10913 : Forces 13 101 8 [1,2,0,0,0,7,6,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step24020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24021⟩, step24022⟩, step24023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24024⟩, step24025⟩, step24026⟩, True.intro⟩
  decide +kernel

theorem step10914 : Forces 13 101 8 [1,2,0,0,0,0,6,5,7,0,0,4] [] Required := by
  refine priced 10003 [(247,p 0xcb26292314818a3954d134618830c2),(494,p 0xcb26292314816a3954cf2c518828c2),(864,p 0xc94a50d2c91c318818c2)] ?_
  decide +kernel

theorem step24027 : Forces 13 101 9 [1,2,0,0,0,0,6,5,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step24028 : Forces 13 101 9 [1,2,8,0,0,0,6,5,0,7,0,4] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step53754 : Forces 13 101 10 [1,2,0,8,0,0,6,5,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step53755 : Forces 13 101 10 [1,2,9,8,0,0,6,5,0,7,0,4] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step53756 : Forces 13 101 10 [1,2,0,8,9,0,6,5,0,7,0,4] [] Required := by
  refine priced 10001 [(159,p 0x3262d464c4a0624e54931441882c518828c2),(952,p 0x3262d464a4a0524e44831439882c518828c2),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53757 : Forces 13 101 10 [1,2,0,8,0,9,6,5,0,7,0,4] [] Required := by
  refine priced 10002 [(476,p 0x3262d464c4a0524e25262241482c518828c2),(953,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53758 : Forces 13 101 10 [1,2,0,8,0,0,6,5,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step104733 : Forces 13 101 11 [1,2,0,8,0,0,6,5,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step104734 : Forces 13 101 11 [1,2,10,8,0,0,6,5,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step257892 : Forces 13 101 13 [1,2,0,8,10,0,6,5,0,7,9,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257893 : Forces 13 101 13 [1,2,12,8,10,0,6,5,0,7,9,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step257894 : Forces 13 101 13 [1,2,0,8,10,12,6,5,0,7,9,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step257895 : Forces 13 101 13 [1,2,0,8,10,0,6,5,12,7,9,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step170225 : Forces 13 101 12 [1,2,0,8,10,0,6,5,0,7,9,4] [] Required := by
  refine splitGap ?_ step257892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257893⟩, True.intro⟩, True.intro⟩, step257894⟩, True.intro⟩, True.intro⟩, step257895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104735 : Forces 13 101 11 [1,2,0,8,10,0,6,5,0,7,9,4] [] Required := by
  refine advance 6 8 ?_ step170225
  decide +kernel

theorem step104736 : Forces 13 101 11 [1,2,0,8,0,10,6,5,0,7,9,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step104737 : Forces 13 101 11 [1,2,0,8,0,0,6,5,10,7,9,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step53759 : Forces 13 101 10 [1,2,0,8,0,0,6,5,0,7,9,4] [] Required := by
  refine splitGap ?_ step104733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104734⟩, True.intro⟩, step104735⟩, step104736⟩, True.intro⟩, True.intro⟩, step104737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24029 : Forces 13 101 9 [1,2,0,8,0,0,6,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step53754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53755⟩, True.intro⟩, step53756⟩, step53757⟩, True.intro⟩, True.intro⟩, step53758⟩, True.intro⟩, step53759⟩, True.intro⟩
  decide +kernel

theorem step53760 : Forces 13 101 10 [1,2,0,0,8,0,6,5,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step53761 : Forces 13 101 10 [1,2,9,0,8,0,6,5,0,7,0,4] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step53762 : Forces 13 101 10 [1,2,0,9,8,0,6,5,0,7,0,4] [] Required := by
  refine priced 10001 [(159,p 0x3262d464c4a0624e54931441882c518828c2),(952,p 0x3262d464a4a0524e44831439882c518828c2),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53763 : Forces 13 101 10 [1,2,0,0,8,9,6,5,0,7,0,4] [] Required := by
  refine priced 9997 [(526,p 0x3262d464c4a05a4e29261292913c618830c2),(527,p 0x64c5a8a92940b1c318818c2),(526,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53764 : Forces 13 101 10 [1,2,0,0,8,0,6,5,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step104738 : Forces 13 101 11 [1,2,0,0,8,0,6,5,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step104739 : Forces 13 101 11 [1,2,10,0,8,0,6,5,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step257896 : Forces 13 101 13 [1,2,0,10,8,0,6,5,0,7,9,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257897 : Forces 13 101 13 [1,2,12,10,8,0,6,5,0,7,9,4] [] Required := by
  refine priced 10000 [(833,p 0x64b4a0524e4483143988),(834,p 0x15252822318a)] ?_
  decide +kernel

theorem step257898 : Forces 13 101 13 [1,2,0,10,8,12,6,5,0,7,9,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step257899 : Forces 13 101 13 [1,2,0,10,8,0,6,5,12,7,9,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step170226 : Forces 13 101 12 [1,2,0,10,8,0,6,5,0,7,9,4] [] Required := by
  refine splitGap ?_ step257896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257897⟩, True.intro⟩, True.intro⟩, step257898⟩, True.intro⟩, True.intro⟩, step257899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104740 : Forces 13 101 11 [1,2,0,10,8,0,6,5,0,7,9,4] [] Required := by
  refine advance 6 8 ?_ step170226
  decide +kernel

theorem step104741 : Forces 13 101 11 [1,2,0,0,8,10,6,5,0,7,9,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step104742 : Forces 13 101 11 [1,2,0,0,8,0,6,5,10,7,9,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step53765 : Forces 13 101 10 [1,2,0,0,8,0,6,5,0,7,9,4] [] Required := by
  refine splitGap ?_ step104738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104739⟩, step104740⟩, True.intro⟩, step104741⟩, True.intro⟩, True.intro⟩, step104742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24030 : Forces 13 101 9 [1,2,0,0,8,0,6,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step53760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53761⟩, step53762⟩, True.intro⟩, step53763⟩, True.intro⟩, True.intro⟩, step53764⟩, True.intro⟩, step53765⟩, True.intro⟩
  decide +kernel

theorem step53766 : Forces 13 101 10 [1,2,0,0,0,8,6,5,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step53767 : Forces 13 101 10 [1,2,9,0,0,8,6,5,0,7,0,4] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step53768 : Forces 13 101 10 [1,2,0,9,0,8,6,5,0,7,0,4] [] Required := by
  refine priced 33 [(1,p 0x3262d464c4a05a4e29262241482c518828c2),(2,p 0x19316a2a5250252722314824418820c2),(2,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53769 : Forces 13 101 10 [1,2,0,0,9,8,6,5,0,7,0,4] [] Required := by
  refine priced 9997 [(526,p 0x3262d464c4a05a4e29261292913c618830c2),(527,p 0x64c5a8a92940b1c318818c2),(526,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53770 : Forces 13 101 10 [1,2,0,0,0,8,6,5,9,7,0,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step104743 : Forces 13 101 11 [1,2,0,0,0,8,6,5,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step104744 : Forces 13 101 11 [1,2,10,0,0,8,6,5,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step257900 : Forces 13 101 13 [1,2,0,10,0,8,6,5,0,7,9,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257901 : Forces 13 101 13 [1,2,12,10,0,8,6,5,0,7,9,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257902 : Forces 13 101 13 [1,2,0,10,12,8,6,5,0,7,9,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step257903 : Forces 13 101 13 [1,2,0,10,0,8,6,5,12,7,9,4] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step170227 : Forces 13 101 12 [1,2,0,10,0,8,6,5,0,7,9,4] [] Required := by
  refine splitGap ?_ step257900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257901⟩, True.intro⟩, step257902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104745 : Forces 13 101 11 [1,2,0,10,0,8,6,5,0,7,9,4] [] Required := by
  refine advance 6 8 ?_ step170227
  decide +kernel

theorem step104746 : Forces 13 101 11 [1,2,0,0,10,8,6,5,0,7,9,4] [] Required := by
  refine priced 9999 [(476,p 0x64c4a05a4e25261292912c518828c2),(1905,p 0x992940b1c318818c2),(952,p 0x2108)] ?_
  decide +kernel

theorem step104747 : Forces 13 101 11 [1,2,0,0,0,8,6,5,10,7,9,4] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step53771 : Forces 13 101 10 [1,2,0,0,0,8,6,5,0,7,9,4] [] Required := by
  refine splitGap ?_ step104743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104744⟩, step104745⟩, step104746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24031 : Forces 13 101 9 [1,2,0,0,0,8,6,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step53766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53767⟩, step53768⟩, step53769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53770⟩, True.intro⟩, step53771⟩, True.intro⟩
  decide +kernel

theorem step24032 : Forces 13 101 9 [1,2,0,0,0,0,6,5,8,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step53772 : Forces 13 101 10 [1,2,0,0,0,0,6,5,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step53773 : Forces 13 101 10 [1,2,9,0,0,0,6,5,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step104748 : Forces 13 101 11 [1,2,0,9,0,0,6,5,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step104749 : Forces 13 101 11 [1,2,10,9,0,0,6,5,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104750 : Forces 13 101 11 [1,2,0,9,10,0,6,5,0,7,8,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step350808 : Forces 13 101 14 [1,2,0,9,0,10,6,5,0,7,8,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350809 : Forces 13 101 14 [1,2,13,9,0,10,6,5,0,7,8,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step404772 : Forces 13 101 15 [1,2,0,9,13,10,6,5,0,7,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404773 : Forces 13 101 15 [1,2,14,9,13,10,6,5,0,7,8,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step404774 : Forces 13 101 15 [1,2,0,9,13,10,6,5,14,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step350810 : Forces 13 101 14 [1,2,0,9,13,10,6,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step404772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350811 : Forces 13 101 14 [1,2,0,9,0,10,6,5,13,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step257904 : Forces 13 101 13 [1,2,0,9,0,10,6,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step350808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350809⟩, True.intro⟩, step350810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170228 : Forces 13 101 12 [1,2,0,9,0,10,6,5,0,7,8,4] [] Required := by
  refine advance 10 12 ?_ step257904
  decide +kernel

theorem step104751 : Forces 13 101 11 [1,2,0,9,0,10,6,5,0,7,8,4] [] Required := by
  refine advance 6 8 ?_ step170228
  decide +kernel

theorem step104752 : Forces 13 101 11 [1,2,0,9,0,0,6,5,10,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step53774 : Forces 13 101 10 [1,2,0,9,0,0,6,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step104748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104749⟩, True.intro⟩, step104750⟩, step104751⟩, True.intro⟩, True.intro⟩, step104752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104753 : Forces 13 101 11 [1,2,0,0,9,0,6,5,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step104754 : Forces 13 101 11 [1,2,10,0,9,0,6,5,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104755 : Forces 13 101 11 [1,2,0,10,9,0,6,5,0,7,8,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step104756 : Forces 13 101 11 [1,2,0,0,9,10,6,5,0,7,8,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step104757 : Forces 13 101 11 [1,2,0,0,9,0,6,5,10,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step53775 : Forces 13 101 10 [1,2,0,0,9,0,6,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step104753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104754⟩, step104755⟩, True.intro⟩, step104756⟩, True.intro⟩, True.intro⟩, step104757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53776 : Forces 13 101 10 [1,2,0,0,0,9,6,5,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step53777 : Forces 13 101 10 [1,2,0,0,0,0,6,5,9,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step24033 : Forces 13 101 9 [1,2,0,0,0,0,6,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step53772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53773⟩, step53774⟩, step53775⟩, step53776⟩, True.intro⟩, True.intro⟩, step53777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10915 : Forces 13 101 8 [1,2,0,0,0,0,6,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step24027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24028⟩, step24029⟩, step24030⟩, step24031⟩, True.intro⟩, True.intro⟩, step24032⟩, True.intro⟩, step24033⟩, True.intro⟩
  decide +kernel

theorem step10916 : Forces 13 101 8 [1,2,0,0,0,0,6,5,0,0,7,4] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step4334 : Forces 13 101 7 [1,2,0,0,0,0,6,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step10909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10910⟩, step10911⟩, step10912⟩, step10913⟩, True.intro⟩, True.intro⟩, step10914⟩, step10915⟩, step10916⟩, True.intro⟩
  decide +kernel

theorem step10917 : Forces 13 101 8 [1,2,0,0,0,0,0,5,6,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1964c52462904d344f2c518828c2),(1,p 0xcb262924d13cd24418820c2),(1,p 0x32629444f34b1c318818c2)] ?_
  decide +kernel

theorem step10918 : Forces 13 101 8 [1,2,7,0,0,0,0,5,6,0,0,4] [] Required := by
  refine priced 10001 [(66,p 0xcb2629231482a9a668c41862083102),(789,p 0xcb2629231482a9a668a41852082902),(66,p 0xcb2629231482699e68a41852082902),(66,p 0xcb2529229482689a58841842082102),(526,p 0x19294a1e6962108),(132,p 0x62d63c63182108),(526,p 0x18b5863182108)] ?_
  decide +kernel

theorem step10919 : Forces 13 101 8 [1,2,0,7,0,0,0,5,6,0,0,4] [] Required := by
  refine priced 10005 [(219,p 0xcb2629231482a9a2394834618830c2),(601,p 0xcb2629231482a9a239482c518828c2),(164,p 0xcb262922d482699a314824418820c2),(164,p 0x65729492689a294824418820c2),(327,p 0xb5ac318c)] ?_
  decide +kernel

theorem step10920 : Forces 13 101 8 [1,2,0,0,7,0,0,5,6,0,0,4] [] Required := by
  refine priced 10002 [(236,p 0xcb2629231482ea92628f34618830c2),(40,p 0xcb2629231482ea92628d34618828c2),(236,p 0xcb2629231482a992628d34618828c2),(433,p 0xcb2629231482a990628d2c518828c2),(79,p 0xc5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step10921 : Forces 13 101 8 [1,2,0,0,0,7,0,5,6,0,0,4] [] Required := by
  refine priced 10004 [(101,p 0xcb2629231482e51cc4d134618830c2),(101,p 0xcb2629231482a49cc4cf34618830c2),(657,p 0xcb2629231482a49cc44d2c518828c2),(202,p 0xcb25a9229482649cc3cd24418820c2),(151,p 0xc5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step10922 : Forces 13 101 8 [1,2,0,0,0,0,7,5,6,0,0,4] [] Required := by
  refine priced 10003 [(247,p 0xcb26292314818a3954d134618830c2),(494,p 0xcb26292314816a3954cf2c518828c2),(864,p 0xc94a50d2c91c318818c2)] ?_
  decide +kernel

theorem step10923 : Forces 13 101 8 [1,2,0,0,0,0,0,5,6,7,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step10924 : Forces 13 101 8 [1,2,0,0,0,0,0,5,6,0,7,4] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step4335 : Forces 13 101 7 [1,2,0,0,0,0,0,5,6,0,0,4] [] Required := by
  refine splitGap ?_ step10917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10918⟩, step10919⟩, step10920⟩, step10921⟩, step10922⟩, True.intro⟩, True.intro⟩, step10923⟩, step10924⟩, True.intro⟩
  decide +kernel

theorem step10925 : Forces 13 101 8 [1,2,0,0,0,0,0,5,0,6,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step10926 : Forces 13 101 8 [1,2,7,0,0,0,0,5,0,6,0,4] [] Required := by
  refine priced 10001 [(253,p 0xc98b51931282a9a268c41852082902),(380,p 0xc98b5192d282a8a268a41852082902),(759,p 0xc98b51529282289a58841842082102),(254,p 0xc98b51525282279a2108),(886,p 0xb5ac79a294a),(379,p 0x2d6b1a294a)] ?_
  decide +kernel

end Pure13L101
