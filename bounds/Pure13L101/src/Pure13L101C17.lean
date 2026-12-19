import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10309 : Forces 13 101 8 [1,2,0,0,0,6,4,0,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f2c518828c2),(1,p 0x196594c941c420c3cd24418820c2),(1,p 0xcb29a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step10310 : Forces 13 101 8 [1,2,7,0,0,6,4,0,0,0,0,5] [] Required := by
  refine collision 0 3 5 7 10 ?_
  decide +kernel

theorem step10311 : Forces 13 101 8 [1,2,0,7,0,6,4,0,0,0,0,5] [] Required := by
  refine priced 6 [(1,p 0xcb2baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step10312 : Forces 13 101 8 [1,2,0,0,7,6,4,0,0,0,0,5] [] Required := by
  refine priced 9998 [(267,p 0xcb2cb2620e2d061482913c718838c2),(266,p 0xcb2cb25a0e290614828f3c718838c2),(534,p 0x32caa890838b1c318818c2),(133,p 0xcaea9084091c318818c2)] ?_
  decide +kernel

theorem step10313 : Forces 13 101 8 [1,2,0,0,0,6,4,7,0,0,0,5] [] Required := by
  refine priced 10005 [(233,p 0xcb2c98940c49c624c5513c618830c2),(232,p 0xcb2c96940a49c524c44f24418820c2),(698,p 0x6595494a04a4e3cd24418820c2),(465,p 0xcae4a523491c318818c2),(232,p 0x5ca5282108)] ?_
  decide +kernel

theorem step10314 : Forces 13 101 8 [1,2,0,0,0,6,4,0,7,0,0,5] [] Required := by
  refine priced 99 [(2,p 0xcb2629264c41c5a0c4d13c718838c2),(2,p 0xcb2629254941c4a0c44f24418820c2),(8,p 0xcb262924c941c420c3cd24418820c2),(3,p 0x657294926420e3c91c318818c2)] ?_
  decide +kernel

theorem step21948 : Forces 13 101 9 [1,2,0,0,0,6,4,0,0,7,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step21949 : Forces 13 101 9 [1,2,8,0,0,6,4,0,0,7,0,5] [] Required := by
  refine collision 1 3 5 7 10 ?_
  decide +kernel

theorem step21950 : Forces 13 101 9 [1,2,0,8,0,6,4,0,0,7,0,5] [] Required := by
  refine priced 10002 [(1250,p 0x64c5a8caa4a0e21061e394824418820c2),(417,p 0x64c5a8aa6420e21061e394824418820c2),(833,p 0xb5ac4210)] ?_
  decide +kernel

theorem step21951 : Forces 13 101 9 [1,2,0,0,8,6,4,0,0,7,0,5] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e2d061482913c718838c2),(1250,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step21952 : Forces 13 101 9 [1,2,0,0,0,6,4,8,0,7,0,5] [] Required := by
  refine priced 10002 [(139,p 0x64c5a8c98940c49c624c5513c718838c2),(833,p 0x64c5a8b94940949c4a4c44d24418820c2),(417,p 0x19316a2a4a503cd24418820c2),(139,p 0x19316a2a4a503491c318818c2)] ?_
  decide +kernel

theorem step21953 : Forces 13 101 9 [1,2,0,0,0,6,4,0,8,7,0,5] [] Required := by
  refine priced 10004 [(167,p 0x64c5a862d264c41c5a0c5513c718838c2),(1000,p 0x64c5a862d254941c420c3cd24418820c2),(166,p 0x64c5a862d24c941c420c3cd24418820c2),(167,p 0x64c5a842103c91c318818c2),(500,p 0xb5ac294a)] ?_
  decide +kernel

theorem step49637 : Forces 13 101 10 [1,2,0,0,0,6,4,0,0,7,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step49638 : Forces 13 101 10 [1,2,9,0,0,6,4,0,0,7,8,5] [] Required := by
  refine priced 10 [(1,p 0xca64a0e21061e68841842082102),(1,p 0x4d3210710830f24420c2104),(1,p 0x1321081a2108),(1,p 0x4a52)] ?_
  decide +kernel

theorem step49639 : Forces 13 101 10 [1,2,0,9,0,6,4,0,0,7,8,5] [] Required := by
  refine priced 10002 [(833,p 0xcaa4a0e250622394824418820c2),(834,p 0xba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step49640 : Forces 13 101 10 [1,2,0,0,9,6,4,0,0,7,8,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step49641 : Forces 13 101 10 [1,2,0,0,0,6,4,9,0,7,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step49642 : Forces 13 101 10 [1,2,0,0,0,6,4,0,9,7,8,5] [] Required := by
  refine priced 9999 [(370,p 0x54941c4a0c44f24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(371,p 0x4c841c420c3cb1c318818c2),(370,p 0x294a)] ?_
  decide +kernel

theorem step21954 : Forces 13 101 9 [1,2,0,0,0,6,4,0,0,7,8,5] [] Required := by
  refine splitGap ?_ step49637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49638⟩, step49639⟩, step49640⟩, True.intro⟩, True.intro⟩, step49641⟩, step49642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10315 : Forces 13 101 8 [1,2,0,0,0,6,4,0,0,7,0,5] [] Required := by
  refine splitGap ?_ step21948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21949⟩, step21950⟩, step21951⟩, True.intro⟩, True.intro⟩, step21952⟩, step21953⟩, True.intro⟩, step21954⟩, True.intro⟩
  decide +kernel

theorem step21955 : Forces 13 101 9 [1,2,0,0,0,6,4,0,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step21956 : Forces 13 101 9 [1,2,8,0,0,6,4,0,0,0,7,5] [] Required := by
  refine collision 1 3 5 7 10 ?_
  decide +kernel

theorem step21957 : Forces 13 101 9 [1,2,0,8,0,6,4,0,0,0,7,5] [] Required := by
  refine priced 6 [(1,p 0x32baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step21958 : Forces 13 101 9 [1,2,0,0,8,6,4,0,0,0,7,5] [] Required := by
  refine priced 9999 [(444,p 0x32cb25a0e29061282913c718838c2),(223,p 0xcae990838d1c318818c2),(889,p 0xcaa990838b1c318818c2)] ?_
  decide +kernel

theorem step21959 : Forces 13 101 9 [1,2,0,0,0,6,4,8,0,0,7,5] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step49643 : Forces 13 101 10 [1,2,0,0,0,6,4,0,8,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step49644 : Forces 13 101 10 [1,2,9,0,0,6,4,0,8,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49645 : Forces 13 101 10 [1,2,0,9,0,6,4,0,8,0,7,5] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step49646 : Forces 13 101 10 [1,2,0,0,9,6,4,0,8,0,7,5] [] Required := by
  refine priced 9999 [(357,p 0x19314932620e2d061482913c718838c2),(476,p 0xc98a493250710830f24418820c2),(596,p 0x5ca52489083891c318818c2)] ?_
  decide +kernel

theorem step49647 : Forces 13 101 10 [1,2,0,0,0,6,4,9,8,0,7,5] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step49648 : Forces 13 101 10 [1,2,0,0,0,6,4,0,8,9,7,5] [] Required := by
  refine priced 9999 [(370,p 0x54941c4a0c44f24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(371,p 0x4c841c420c3cb1c318818c2),(370,p 0x294a)] ?_
  decide +kernel

theorem step21960 : Forces 13 101 9 [1,2,0,0,0,6,4,0,8,0,7,5] [] Required := by
  refine splitGap ?_ step49643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49644⟩, step49645⟩, step49646⟩, True.intro⟩, True.intro⟩, step49647⟩, True.intro⟩, step49648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49649 : Forces 13 101 10 [1,2,0,0,0,6,4,0,0,8,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step49650 : Forces 13 101 10 [1,2,9,0,0,6,4,0,0,8,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49651 : Forces 13 101 10 [1,2,0,9,0,6,4,0,0,8,7,5] [] Required := by
  refine priced 10002 [(476,p 0xcaa4a0e250622394824418820c2),(238,p 0xca64a0e210622394824418820c2),(238,p 0xba64a0e21061e394824418820c2),(715,p 0xba64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step49652 : Forces 13 101 10 [1,2,0,0,9,6,4,0,0,8,7,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step49653 : Forces 13 101 10 [1,2,0,0,0,6,4,9,0,8,7,5] [] Required := by
  refine priced 10003 [(667,p 0xc96940a49c4a4c44f24418820c2),(2000,p 0x4a523491c318818c2),(1333,p 0x2529162108)] ?_
  decide +kernel

theorem step49654 : Forces 13 101 10 [1,2,0,0,0,6,4,0,9,8,7,5] [] Required := by
  refine priced 9999 [(370,p 0x54941c4a0c44f24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(371,p 0x4c841c420c3cb1c318818c2),(370,p 0x294a)] ?_
  decide +kernel

theorem step21961 : Forces 13 101 9 [1,2,0,0,0,6,4,0,0,8,7,5] [] Required := by
  refine splitGap ?_ step49649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49650⟩, step49651⟩, step49652⟩, True.intro⟩, True.intro⟩, step49653⟩, step49654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10316 : Forces 13 101 8 [1,2,0,0,0,6,4,0,0,0,7,5] [] Required := by
  refine splitGap ?_ step21955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21956⟩, step21957⟩, step21958⟩, True.intro⟩, True.intro⟩, step21959⟩, step21960⟩, step21961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4126 : Forces 13 101 7 [1,2,0,0,0,6,4,0,0,0,0,5] [] Required := by
  refine splitGap ?_ step10309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10310⟩, step10311⟩, step10312⟩, True.intro⟩, True.intro⟩, step10313⟩, step10314⟩, step10315⟩, step10316⟩, True.intro⟩
  decide +kernel

theorem step10317 : Forces 13 101 8 [1,2,0,0,0,0,4,6,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19659312812939344f2c518828c2),(1,p 0x1965925281293913cd24418820c2),(1,p 0xcb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step10318 : Forces 13 101 8 [1,2,7,0,0,0,4,6,0,0,0,5] [] Required := by
  refine collision 0 3 6 8 10 ?_
  decide +kernel

theorem step10319 : Forces 13 101 8 [1,2,0,7,0,0,4,6,0,0,0,5] [] Required := by
  refine priced 10001 [(167,p 0xcb2c98940b49c9a241482c518828c2),(500,p 0xcb2c96940a49c9a241482c518828c2),(333,p 0xcb2b94940949c89e314824418820c2),(333,p 0x6595494a089a294824418820c2),(334,p 0x2e5294)] ?_
  decide +kernel

theorem step10320 : Forces 13 101 8 [1,2,0,0,7,0,4,6,0,0,0,5] [] Required := by
  refine priced 9999 [(952,p 0xcb2c96940a49c990628f2c518828c2),(477,p 0x195c94a478c62891c318818c2),(476,p 0x2e5294)] ?_
  decide +kernel

theorem step10321 : Forces 13 101 8 [1,2,0,0,0,7,4,6,0,0,0,5] [] Required := by
  refine priced 10005 [(233,p 0xcb2c98940c49c624c5513c618830c2),(232,p 0xcb2c96940a49c524c44f24418820c2),(698,p 0x6595494a04a4e3cd24418820c2),(465,p 0xcae4a523491c318818c2),(232,p 0x5ca5282108)] ?_
  decide +kernel

theorem step10322 : Forces 13 101 8 [1,2,0,0,0,0,4,6,7,0,0,5] [] Required := by
  refine priced 10001 [(286,p 0xcb26292314816a3954cf2c518828c2),(571,p 0x659314918a41344f2c518828c2),(286,p 0x659294914a4133cb24418820c2)] ?_
  decide +kernel

theorem step21962 : Forces 13 101 9 [1,2,0,0,0,0,4,6,0,7,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step21963 : Forces 13 101 9 [1,2,8,0,0,0,4,6,0,7,0,5] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step21964 : Forces 13 101 9 [1,2,0,8,0,0,4,6,0,7,0,5] [] Required := by
  refine priced 33 [(3,p 0x64c5a8c96940a49c9a239482c518828c2),(1,p 0x3262d45494a089a294824418820c2),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step21965 : Forces 13 101 9 [1,2,0,0,8,0,4,6,0,7,0,5] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c990628f2c518828c2),(666,p 0x64c5a8a94940949c890628b24418820c2)] ?_
  decide +kernel

theorem step21966 : Forces 13 101 9 [1,2,0,0,0,8,4,6,0,7,0,5] [] Required := by
  refine priced 10002 [(139,p 0x64c5a8c98940c49c624c5513c718838c2),(833,p 0x64c5a8b94940949c4a4c44d24418820c2),(417,p 0x19316a2a4a503cd24418820c2),(139,p 0x19316a2a4a503491c318818c2)] ?_
  decide +kernel

theorem step21967 : Forces 13 101 9 [1,2,0,0,0,0,4,6,8,7,0,5] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step49655 : Forces 13 101 10 [1,2,0,0,0,0,4,6,0,7,8,5] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step49656 : Forces 13 101 10 [1,2,9,0,0,0,4,6,0,7,8,5] [] Required := by
  refine priced 10002 [(1429,p 0xb94940949c89e58841842082102),(1428,p 0x94a47962108)] ?_
  decide +kernel

theorem step49657 : Forces 13 101 10 [1,2,0,9,0,0,4,6,0,7,8,5] [] Required := by
  refine priced 10001 [(333,p 0xc98940b49c9a241482c518828c2),(334,p 0xc96940a49c9a241482c518828c2),(666,p 0xa92940949c89e294824418820c2)] ?_
  decide +kernel

theorem step165762 : Forces 13 101 12 [1,2,0,0,9,0,4,6,0,7,8,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step165763 : Forces 13 101 12 [1,2,11,0,9,0,4,6,0,7,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step165764 : Forces 13 101 12 [1,2,0,11,9,0,4,6,0,7,8,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step165765 : Forces 13 101 12 [1,2,0,0,9,11,4,6,0,7,8,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step165766 : Forces 13 101 12 [1,2,0,0,9,0,4,6,11,7,8,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step100289 : Forces 13 101 11 [1,2,0,0,9,0,4,6,0,7,8,5] [] Required := by
  refine splitGap ?_ step165762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165763⟩, step165764⟩, True.intro⟩, step165765⟩, True.intro⟩, True.intro⟩, step165766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49658 : Forces 13 101 10 [1,2,0,0,9,0,4,6,0,7,8,5] [] Required := by
  refine advance 6 8 ?_ step100289
  decide +kernel

theorem step49659 : Forces 13 101 10 [1,2,0,0,0,9,4,6,0,7,8,5] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step49660 : Forces 13 101 10 [1,2,0,0,0,0,4,6,9,7,8,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step21968 : Forces 13 101 9 [1,2,0,0,0,0,4,6,0,7,8,5] [] Required := by
  refine splitGap ?_ step49655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49656⟩, step49657⟩, step49658⟩, step49659⟩, True.intro⟩, True.intro⟩, step49660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10323 : Forces 13 101 8 [1,2,0,0,0,0,4,6,0,7,0,5] [] Required := by
  refine splitGap ?_ step21962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21963⟩, step21964⟩, step21965⟩, step21966⟩, True.intro⟩, True.intro⟩, step21967⟩, True.intro⟩, step21968⟩, True.intro⟩
  decide +kernel

theorem step21969 : Forces 13 101 9 [1,2,0,0,0,0,4,6,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step21970 : Forces 13 101 9 [1,2,8,0,0,0,4,6,0,0,7,5] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step21971 : Forces 13 101 9 [1,2,0,8,0,0,4,6,0,0,7,5] [] Required := by
  refine priced 10001 [(333,p 0x32c98940b49c9a241482c518828c2),(334,p 0x32c96940a49c9a241482c518828c2),(666,p 0x32a92940949c89e294824418820c2)] ?_
  decide +kernel

theorem step49661 : Forces 13 101 10 [1,2,0,0,8,0,4,6,0,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step49662 : Forces 13 101 10 [1,2,9,0,8,0,4,6,0,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49663 : Forces 13 101 10 [1,2,0,9,8,0,4,6,0,0,7,5] [] Required := by
  refine priced 9999 [(444,p 0x1964c4a0524e4c831441882c518828c2),(223,p 0x1964b4a0524e44831441882c518828c2),(222,p 0x1964a4a04a4e44831441882c518828c2),(222,p 0x1964a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step49664 : Forces 13 101 10 [1,2,0,0,8,9,4,6,0,0,7,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step49665 : Forces 13 101 10 [1,2,0,0,8,0,4,6,9,0,7,5] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step165767 : Forces 13 101 12 [1,2,0,0,8,0,4,6,0,9,7,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step165768 : Forces 13 101 12 [1,2,11,0,8,0,4,6,0,9,7,5] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step165769 : Forces 13 101 12 [1,2,0,11,8,0,4,6,0,9,7,5] [] Required := by
  refine priced 10000 [(556,p 0x64b4a0524e4c831441882c518828c2),(277,p 0x64b4a0524e44831439882c518828c2),(278,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step165770 : Forces 13 101 12 [1,2,0,0,8,11,4,6,0,9,7,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step165771 : Forces 13 101 12 [1,2,0,0,8,0,4,6,11,9,7,5] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step100290 : Forces 13 101 11 [1,2,0,0,8,0,4,6,0,9,7,5] [] Required := by
  refine splitGap ?_ step165767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165768⟩, step165769⟩, True.intro⟩, step165770⟩, True.intro⟩, True.intro⟩, step165771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49666 : Forces 13 101 10 [1,2,0,0,8,0,4,6,0,9,7,5] [] Required := by
  refine advance 6 8 ?_ step100290
  decide +kernel

theorem step21972 : Forces 13 101 9 [1,2,0,0,8,0,4,6,0,0,7,5] [] Required := by
  refine splitGap ?_ step49661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49662⟩, step49663⟩, True.intro⟩, step49664⟩, True.intro⟩, True.intro⟩, step49665⟩, step49666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21973 : Forces 13 101 9 [1,2,0,0,0,8,4,6,0,0,7,5] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step21974 : Forces 13 101 9 [1,2,0,0,0,0,4,6,8,0,7,5] [] Required := by
  refine priced 33 [(1,p 0x326292314818a3954cf2c518828c2),(2,p 0x19314918a41344f2c518828c2),(2,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step49667 : Forces 13 101 10 [1,2,0,0,0,0,4,6,0,8,7,5] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step49668 : Forces 13 101 10 [1,2,9,0,0,0,4,6,0,8,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step165772 : Forces 13 101 12 [1,2,0,9,0,0,4,6,0,8,7,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step165773 : Forces 13 101 12 [1,2,11,9,0,0,4,6,0,8,7,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step165774 : Forces 13 101 12 [1,2,0,9,11,0,4,6,0,8,7,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step165775 : Forces 13 101 12 [1,2,0,9,0,11,4,6,0,8,7,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step165776 : Forces 13 101 12 [1,2,0,9,0,0,4,6,11,8,7,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step100291 : Forces 13 101 11 [1,2,0,9,0,0,4,6,0,8,7,5] [] Required := by
  refine splitGap ?_ step165772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165773⟩, True.intro⟩, step165774⟩, step165775⟩, True.intro⟩, True.intro⟩, step165776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49669 : Forces 13 101 10 [1,2,0,9,0,0,4,6,0,8,7,5] [] Required := by
  refine advance 6 8 ?_ step100291
  decide +kernel

theorem step165777 : Forces 13 101 12 [1,2,0,0,9,0,4,6,0,8,7,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step165778 : Forces 13 101 12 [1,2,11,0,9,0,4,6,0,8,7,5] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831468a41852082902),(715,p 0x1294863182108),(2857,p 0x63182108),(714,p 0x318c)] ?_
  decide +kernel

theorem step165779 : Forces 13 101 12 [1,2,0,11,9,0,4,6,0,8,7,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step165780 : Forces 13 101 12 [1,2,0,0,9,11,4,6,0,8,7,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step165781 : Forces 13 101 12 [1,2,0,0,9,0,4,6,11,8,7,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step100292 : Forces 13 101 11 [1,2,0,0,9,0,4,6,0,8,7,5] [] Required := by
  refine splitGap ?_ step165777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165778⟩, step165779⟩, True.intro⟩, step165780⟩, True.intro⟩, True.intro⟩, step165781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49670 : Forces 13 101 10 [1,2,0,0,9,0,4,6,0,8,7,5] [] Required := by
  refine advance 6 8 ?_ step100292
  decide +kernel

theorem step49671 : Forces 13 101 10 [1,2,0,0,0,9,4,6,0,8,7,5] [] Required := by
  refine priced 10004 [(417,p 0xc98940c49c524c4512c518828c2),(1666,p 0x264a5034b1c318818c2),(417,p 0x264a502c91c318818c2),(1667,p 0x2108)] ?_
  decide +kernel

theorem step49672 : Forces 13 101 10 [1,2,0,0,0,0,4,6,9,8,7,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step21975 : Forces 13 101 9 [1,2,0,0,0,0,4,6,0,8,7,5] [] Required := by
  refine splitGap ?_ step49667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49668⟩, step49669⟩, step49670⟩, step49671⟩, True.intro⟩, True.intro⟩, step49672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10324 : Forces 13 101 8 [1,2,0,0,0,0,4,6,0,0,7,5] [] Required := by
  refine splitGap ?_ step21969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21970⟩, step21971⟩, step21972⟩, step21973⟩, True.intro⟩, True.intro⟩, step21974⟩, step21975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4127 : Forces 13 101 7 [1,2,0,0,0,0,4,6,0,0,0,5] [] Required := by
  refine splitGap ?_ step10317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10318⟩, step10319⟩, step10320⟩, step10321⟩, True.intro⟩, True.intro⟩, step10322⟩, step10323⟩, step10324⟩, True.intro⟩
  decide +kernel

end Pure13L101
