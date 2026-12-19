import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10405 : Forces 13 101 8 [1,2,0,0,0,0,6,4,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19659312812939344f2c518828c2),(1,p 0x1965925281293913cd24418820c2),(1,p 0xcb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step10406 : Forces 13 101 8 [1,2,7,0,0,0,6,4,0,0,0,5] [] Required := by
  refine collision 0 3 6 8 10 ?_
  decide +kernel

theorem step10407 : Forces 13 101 8 [1,2,0,7,0,0,6,4,0,0,0,5] [] Required := by
  refine priced 10001 [(167,p 0xcb2c98940b49c9a241482c518828c2),(500,p 0xcb2c96940a49c9a241482c518828c2),(333,p 0xcb2b94940949c89e314824418820c2),(333,p 0x6595494a089a294824418820c2),(334,p 0x2e5294)] ?_
  decide +kernel

theorem step22165 : Forces 13 101 9 [1,2,0,0,7,0,6,4,0,0,0,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step22166 : Forces 13 101 9 [1,2,8,0,7,0,6,4,0,0,0,5] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step22167 : Forces 13 101 9 [1,2,0,8,7,0,6,4,0,0,0,5] [] Required := by
  refine priced 9997 [(357,p 0x65964c4a0524e4c8314418834518828c2),(357,p 0x65964c4a04a4e4c831439882c518828c2),(357,p 0x65964a4a04a4e44831439882c518828c2),(715,p 0x2e5294)] ?_
  decide +kernel

theorem step22168 : Forces 13 101 9 [1,2,0,0,7,8,6,4,0,0,0,5] [] Required := by
  refine priced 10000 [(833,p 0x32cb26250252712930f2c518828c2),(834,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step22169 : Forces 13 101 9 [1,2,0,0,7,0,6,4,8,0,0,5] [] Required := by
  refine priced 10 [(1,p 0x659314916a40a51c992628f2c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step22170 : Forces 13 101 9 [1,2,0,0,7,0,6,4,0,8,0,5] [] Required := by
  refine priced 33 [(2,p 0x64c5a8c96940a49c990628f2c518828c2),(1,p 0x64c5a8c96940a49c890628f2c518828c2),(1,p 0x3262d45494a088e628b1c318818c2),(1,p 0x325ad425290e63091c318818c2)] ?_
  decide +kernel

theorem step49991 : Forces 13 101 10 [1,2,0,0,7,0,6,4,0,0,8,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step49992 : Forces 13 101 10 [1,2,9,0,7,0,6,4,0,0,8,5] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step49993 : Forces 13 101 10 [1,2,0,9,7,0,6,4,0,0,8,5] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(555,p 0x1964a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step49994 : Forces 13 101 10 [1,2,0,0,7,9,6,4,0,0,8,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step49995 : Forces 13 101 10 [1,2,0,0,7,0,6,4,9,0,8,5] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step165835 : Forces 13 101 12 [1,2,0,0,7,0,6,4,0,9,8,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step165836 : Forces 13 101 12 [1,2,11,0,7,0,6,4,0,9,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step165837 : Forces 13 101 12 [1,2,0,11,7,0,6,4,0,9,8,5] [] Required := by
  refine priced 10000 [(556,p 0x64b4a0524e4c831441882c518828c2),(277,p 0x64b4a0524e44831439882c518828c2),(278,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step165838 : Forces 13 101 12 [1,2,0,0,7,11,6,4,0,9,8,5] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step165839 : Forces 13 101 12 [1,2,0,0,7,0,6,4,11,9,8,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step100613 : Forces 13 101 11 [1,2,0,0,7,0,6,4,0,9,8,5] [] Required := by
  refine splitGap ?_ step165835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165836⟩, step165837⟩, True.intro⟩, step165838⟩, True.intro⟩, True.intro⟩, step165839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49996 : Forces 13 101 10 [1,2,0,0,7,0,6,4,0,9,8,5] [] Required := by
  refine advance 6 8 ?_ step100613
  decide +kernel

theorem step22171 : Forces 13 101 9 [1,2,0,0,7,0,6,4,0,0,8,5] [] Required := by
  refine splitGap ?_ step49991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49992⟩, step49993⟩, True.intro⟩, step49994⟩, True.intro⟩, True.intro⟩, step49995⟩, step49996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10408 : Forces 13 101 8 [1,2,0,0,7,0,6,4,0,0,0,5] [] Required := by
  refine splitGap ?_ step22165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22166⟩, step22167⟩, True.intro⟩, step22168⟩, True.intro⟩, True.intro⟩, step22169⟩, step22170⟩, step22171⟩, True.intro⟩
  decide +kernel

theorem step10409 : Forces 13 101 8 [1,2,0,0,0,7,6,4,0,0,0,5] [] Required := by
  refine priced 10003 [(351,p 0xcb2c98940c49c5a4c4d134618830c2),(702,p 0x65954a4a04a4e3cd24418820c2),(351,p 0x32ca64a5034b1c318818c2),(175,p 0xcae4a522c91c318818c2)] ?_
  decide +kernel

theorem step10410 : Forces 13 101 8 [1,2,0,0,0,0,6,4,7,0,0,5] [] Required := by
  refine priced 10001 [(286,p 0xcb26292314816a3954cf2c518828c2),(571,p 0x659314918a41344f2c518828c2),(286,p 0x659294914a4133cb24418820c2)] ?_
  decide +kernel

theorem step22172 : Forces 13 101 9 [1,2,0,0,0,0,6,4,0,7,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step22173 : Forces 13 101 9 [1,2,8,0,0,0,6,4,0,7,0,5] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step22174 : Forces 13 101 9 [1,2,0,8,0,0,6,4,0,7,0,5] [] Required := by
  refine priced 33 [(3,p 0x64c5a8c96940a49c9a239482c518828c2),(1,p 0x3262d45494a089a294824418820c2),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step22175 : Forces 13 101 9 [1,2,0,0,8,0,6,4,0,7,0,5] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c990628f2c518828c2),(666,p 0x64c5a8a94940949c890628b24418820c2)] ?_
  decide +kernel

theorem step22176 : Forces 13 101 9 [1,2,0,0,0,8,6,4,0,7,0,5] [] Required := by
  refine priced 6 [(1,p 0x3262d45ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step22177 : Forces 13 101 9 [1,2,0,0,0,0,6,4,8,7,0,5] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step49997 : Forces 13 101 10 [1,2,0,0,0,0,6,4,0,7,8,5] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step49998 : Forces 13 101 10 [1,2,9,0,0,0,6,4,0,7,8,5] [] Required := by
  refine priced 10002 [(1429,p 0xb94940949c89e58841842082102),(1428,p 0x94a47962108)] ?_
  decide +kernel

theorem step165840 : Forces 13 101 12 [1,2,0,9,0,0,6,4,0,7,8,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step165841 : Forces 13 101 12 [1,2,11,9,0,0,6,4,0,7,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step165842 : Forces 13 101 12 [1,2,0,9,11,0,6,4,0,7,8,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step253196 : Forces 13 101 13 [1,2,0,9,0,11,6,4,0,7,8,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253197 : Forces 13 101 13 [1,2,12,9,0,11,6,4,0,7,8,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step253198 : Forces 13 101 13 [1,2,0,9,12,11,6,4,0,7,8,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step253199 : Forces 13 101 13 [1,2,0,9,0,11,6,4,12,7,8,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step165843 : Forces 13 101 12 [1,2,0,9,0,11,6,4,0,7,8,5] [] Required := by
  refine splitGap ?_ step253196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253197⟩, True.intro⟩, step253198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165844 : Forces 13 101 12 [1,2,0,9,0,0,6,4,11,7,8,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step100614 : Forces 13 101 11 [1,2,0,9,0,0,6,4,0,7,8,5] [] Required := by
  refine splitGap ?_ step165840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165841⟩, True.intro⟩, step165842⟩, step165843⟩, True.intro⟩, True.intro⟩, step165844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49999 : Forces 13 101 10 [1,2,0,9,0,0,6,4,0,7,8,5] [] Required := by
  refine advance 6 8 ?_ step100614
  decide +kernel

theorem step165845 : Forces 13 101 12 [1,2,0,0,9,0,6,4,0,7,8,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step165846 : Forces 13 101 12 [1,2,11,0,9,0,6,4,0,7,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step165847 : Forces 13 101 12 [1,2,0,11,9,0,6,4,0,7,8,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step165848 : Forces 13 101 12 [1,2,0,0,9,11,6,4,0,7,8,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step165849 : Forces 13 101 12 [1,2,0,0,9,0,6,4,11,7,8,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step100615 : Forces 13 101 11 [1,2,0,0,9,0,6,4,0,7,8,5] [] Required := by
  refine splitGap ?_ step165845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165846⟩, step165847⟩, True.intro⟩, step165848⟩, True.intro⟩, True.intro⟩, step165849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50000 : Forces 13 101 10 [1,2,0,0,9,0,6,4,0,7,8,5] [] Required := by
  refine advance 6 8 ?_ step100615
  decide +kernel

theorem step50001 : Forces 13 101 10 [1,2,0,0,0,9,6,4,0,7,8,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step50002 : Forces 13 101 10 [1,2,0,0,0,0,6,4,9,7,8,5] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step22178 : Forces 13 101 9 [1,2,0,0,0,0,6,4,0,7,8,5] [] Required := by
  refine splitGap ?_ step49997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49998⟩, step49999⟩, step50000⟩, step50001⟩, True.intro⟩, True.intro⟩, step50002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10411 : Forces 13 101 8 [1,2,0,0,0,0,6,4,0,7,0,5] [] Required := by
  refine splitGap ?_ step22172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22173⟩, step22174⟩, step22175⟩, step22176⟩, True.intro⟩, True.intro⟩, step22177⟩, True.intro⟩, step22178⟩, True.intro⟩
  decide +kernel

theorem step22179 : Forces 13 101 9 [1,2,0,0,0,0,6,4,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step22180 : Forces 13 101 9 [1,2,8,0,0,0,6,4,0,0,7,5] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step50003 : Forces 13 101 10 [1,2,0,8,0,0,6,4,0,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step50004 : Forces 13 101 10 [1,2,9,8,0,0,6,4,0,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step50005 : Forces 13 101 10 [1,2,0,8,9,0,6,4,0,0,7,5] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(555,p 0x1964a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step50006 : Forces 13 101 10 [1,2,0,8,0,9,6,4,0,0,7,5] [] Required := by
  refine priced 10002 [(476,p 0x1964c4a0524e25262241482c518828c2),(953,p 0xcaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step50007 : Forces 13 101 10 [1,2,0,8,0,0,6,4,9,0,7,5] [] Required := by
  refine priced 10002 [(529,p 0x19314918a40b51c9a239482c518828c2),(265,p 0x19314914a40a51c9a239482c518828c2),(158,p 0x64b52499e314824418820c2),(159,p 0x64a52499e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step165850 : Forces 13 101 12 [1,2,0,8,0,0,6,4,0,9,7,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step165851 : Forces 13 101 12 [1,2,11,8,0,0,6,4,0,9,7,5] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step165852 : Forces 13 101 12 [1,2,0,8,11,0,6,4,0,9,7,5] [] Required := by
  refine priced 10002 [(667,p 0x64b4a0524e4c831441882c518828c2),(333,p 0x64b4a0524e44831439882c518828c2),(167,p 0x13252822318a24418820c2)] ?_
  decide +kernel

theorem step165853 : Forces 13 101 12 [1,2,0,8,0,11,6,4,0,9,7,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step165854 : Forces 13 101 12 [1,2,0,8,0,0,6,4,11,9,7,5] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step100616 : Forces 13 101 11 [1,2,0,8,0,0,6,4,0,9,7,5] [] Required := by
  refine splitGap ?_ step165850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165851⟩, True.intro⟩, step165852⟩, step165853⟩, True.intro⟩, True.intro⟩, step165854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50008 : Forces 13 101 10 [1,2,0,8,0,0,6,4,0,9,7,5] [] Required := by
  refine advance 6 8 ?_ step100616
  decide +kernel

theorem step22181 : Forces 13 101 9 [1,2,0,8,0,0,6,4,0,0,7,5] [] Required := by
  refine splitGap ?_ step50003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50004⟩, True.intro⟩, step50005⟩, step50006⟩, True.intro⟩, True.intro⟩, step50007⟩, step50008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50009 : Forces 13 101 10 [1,2,0,0,8,0,6,4,0,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step50010 : Forces 13 101 10 [1,2,9,0,8,0,6,4,0,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step50011 : Forces 13 101 10 [1,2,0,9,8,0,6,4,0,0,7,5] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(555,p 0x1964a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step50012 : Forces 13 101 10 [1,2,0,0,8,9,6,4,0,0,7,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step50013 : Forces 13 101 10 [1,2,0,0,8,0,6,4,9,0,7,5] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step165855 : Forces 13 101 12 [1,2,0,0,8,0,6,4,0,9,7,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step165856 : Forces 13 101 12 [1,2,11,0,8,0,6,4,0,9,7,5] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831468a41852082902),(715,p 0x1294863182108),(2857,p 0x63182108),(714,p 0x318c)] ?_
  decide +kernel

theorem step349105 : Forces 13 101 14 [1,2,0,11,8,0,6,4,0,9,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349106 : Forces 13 101 14 [1,2,13,11,8,0,6,4,0,9,7,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step349107 : Forces 13 101 14 [1,2,0,11,8,13,6,4,0,9,7,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step349108 : Forces 13 101 14 [1,2,0,11,8,0,6,4,13,9,7,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step253200 : Forces 13 101 13 [1,2,0,11,8,0,6,4,0,9,7,5] [] Required := by
  refine splitGap ?_ step349105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349106⟩, True.intro⟩, True.intro⟩, step349107⟩, True.intro⟩, True.intro⟩, step349108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165857 : Forces 13 101 12 [1,2,0,11,8,0,6,4,0,9,7,5] [] Required := by
  refine advance 10 12 ?_ step253200
  decide +kernel

theorem step165858 : Forces 13 101 12 [1,2,0,0,8,11,6,4,0,9,7,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step165859 : Forces 13 101 12 [1,2,0,0,8,0,6,4,11,9,7,5] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step100617 : Forces 13 101 11 [1,2,0,0,8,0,6,4,0,9,7,5] [] Required := by
  refine splitGap ?_ step165855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165856⟩, step165857⟩, True.intro⟩, step165858⟩, True.intro⟩, True.intro⟩, step165859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50014 : Forces 13 101 10 [1,2,0,0,8,0,6,4,0,9,7,5] [] Required := by
  refine advance 6 8 ?_ step100617
  decide +kernel

theorem step22182 : Forces 13 101 9 [1,2,0,0,8,0,6,4,0,0,7,5] [] Required := by
  refine splitGap ?_ step50009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50010⟩, step50011⟩, True.intro⟩, step50012⟩, True.intro⟩, True.intro⟩, step50013⟩, step50014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22183 : Forces 13 101 9 [1,2,0,0,0,8,6,4,0,0,7,5] [] Required := by
  refine priced 6 [(1,p 0x195ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step22184 : Forces 13 101 9 [1,2,0,0,0,0,6,4,8,0,7,5] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step50015 : Forces 13 101 10 [1,2,0,0,0,0,6,4,0,8,7,5] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step50016 : Forces 13 101 10 [1,2,9,0,0,0,6,4,0,8,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step165860 : Forces 13 101 12 [1,2,0,9,0,0,6,4,0,8,7,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step165861 : Forces 13 101 12 [1,2,11,9,0,0,6,4,0,8,7,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step165862 : Forces 13 101 12 [1,2,0,9,11,0,6,4,0,8,7,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step349109 : Forces 13 101 14 [1,2,0,9,0,11,6,4,0,8,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349110 : Forces 13 101 14 [1,2,13,9,0,11,6,4,0,8,7,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step403963 : Forces 13 101 15 [1,2,0,9,13,11,6,4,0,8,7,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step403964 : Forces 13 101 15 [1,2,14,9,13,11,6,4,0,8,7,5] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step403965 : Forces 13 101 15 [1,2,0,9,13,11,6,4,14,8,7,5] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step349111 : Forces 13 101 14 [1,2,0,9,13,11,6,4,0,8,7,5] [] Required := by
  refine splitGap ?_ step403963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349112 : Forces 13 101 14 [1,2,0,9,0,11,6,4,13,8,7,5] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step253201 : Forces 13 101 13 [1,2,0,9,0,11,6,4,0,8,7,5] [] Required := by
  refine splitGap ?_ step349109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349110⟩, True.intro⟩, step349111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165863 : Forces 13 101 12 [1,2,0,9,0,11,6,4,0,8,7,5] [] Required := by
  refine advance 10 12 ?_ step253201
  decide +kernel

theorem step165864 : Forces 13 101 12 [1,2,0,9,0,0,6,4,11,8,7,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step100618 : Forces 13 101 11 [1,2,0,9,0,0,6,4,0,8,7,5] [] Required := by
  refine splitGap ?_ step165860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165861⟩, True.intro⟩, step165862⟩, step165863⟩, True.intro⟩, True.intro⟩, step165864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50017 : Forces 13 101 10 [1,2,0,9,0,0,6,4,0,8,7,5] [] Required := by
  refine advance 6 8 ?_ step100618
  decide +kernel

theorem step165865 : Forces 13 101 12 [1,2,0,0,9,0,6,4,0,8,7,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step165866 : Forces 13 101 12 [1,2,11,0,9,0,6,4,0,8,7,5] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831468a41852082902),(715,p 0x1294863182108),(2857,p 0x63182108),(714,p 0x318c)] ?_
  decide +kernel

theorem step165867 : Forces 13 101 12 [1,2,0,11,9,0,6,4,0,8,7,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step165868 : Forces 13 101 12 [1,2,0,0,9,11,6,4,0,8,7,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step165869 : Forces 13 101 12 [1,2,0,0,9,0,6,4,11,8,7,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step100619 : Forces 13 101 11 [1,2,0,0,9,0,6,4,0,8,7,5] [] Required := by
  refine splitGap ?_ step165865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165866⟩, step165867⟩, True.intro⟩, step165868⟩, True.intro⟩, True.intro⟩, step165869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50018 : Forces 13 101 10 [1,2,0,0,9,0,6,4,0,8,7,5] [] Required := by
  refine advance 6 8 ?_ step100619
  decide +kernel

theorem step50019 : Forces 13 101 10 [1,2,0,0,0,9,6,4,0,8,7,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step50020 : Forces 13 101 10 [1,2,0,0,0,0,6,4,9,8,7,5] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step22185 : Forces 13 101 9 [1,2,0,0,0,0,6,4,0,8,7,5] [] Required := by
  refine splitGap ?_ step50015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50016⟩, step50017⟩, step50018⟩, step50019⟩, True.intro⟩, True.intro⟩, step50020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10412 : Forces 13 101 8 [1,2,0,0,0,0,6,4,0,0,7,5] [] Required := by
  refine splitGap ?_ step22179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22180⟩, step22181⟩, step22182⟩, step22183⟩, True.intro⟩, True.intro⟩, step22184⟩, step22185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4163 : Forces 13 101 7 [1,2,0,0,0,0,6,4,0,0,0,5] [] Required := by
  refine splitGap ?_ step10405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10406⟩, step10407⟩, step10408⟩, step10409⟩, True.intro⟩, True.intro⟩, step10410⟩, step10411⟩, step10412⟩, True.intro⟩
  decide +kernel

theorem step4164 : Forces 13 101 7 [1,2,0,0,0,0,0,4,6,0,0,5] [] Required := by
  refine priced 51 [(1,p 0x1964c52462905d54cf34618830c2),(1,p 0x1964c524629055344f2c518828c2),(2,p 0x1964c524629055344d2c518828c2),(1,p 0x1964c52462904d344d2c518828c2),(1,p 0xc5ac88c63091c318818c2)] ?_
  decide +kernel

end Pure13L101
