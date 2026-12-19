import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20729 : Forces 13 101 8 [4,1,0,0,0,0,3,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19659312812939344f2c518828c2),(1,p 0x1965925281293913cd24418820c2),(1,p 0xcb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step20730 : Forces 13 101 8 [4,1,7,0,0,0,3,6,0,0,0,2] [] Required := by
  refine priced 10000 [(156,p 0xcb2c96940a49c9a268a41852082902),(469,p 0xcb2b94940949c8a258a41852082902),(156,p 0xcb2b94940949c89a58a41852082902),(157,p 0xcb2b94940949c89a58a41852082102),(468,p 0xcb2a94940949c89a58841842082102),(156,p 0x195494a47962108),(1251,p 0x65525291e294a),(156,p 0x64a528294a)] ?_
  decide +kernel

theorem step20731 : Forces 13 101 8 [4,1,0,7,0,0,3,6,0,0,0,2] [] Required := by
  refine priced 10001 [(222,p 0xcb2c98940c49c9a241482c518828c2),(445,p 0xcb2c96940a49c9a241482c518828c2),(666,p 0xcb2a92940949c89e294824418820c2),(667,p 0x325294)] ?_
  decide +kernel

theorem step47506 : Forces 13 101 9 [4,1,0,0,7,0,3,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step47507 : Forces 13 101 9 [4,1,8,0,7,0,3,6,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 9 ?_
  decide +kernel

theorem step47508 : Forces 13 101 9 [4,1,0,8,7,0,3,6,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0x65964c4a05a4e4c831441882c518828c2),(222,p 0x65964b4a0524e44831441882c518828c2),(445,p 0x65964a4a0524e44831441882c518828c2),(222,p 0x65964a4a0524e44831439882c518828c2),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step47509 : Forces 13 101 9 [4,1,0,0,7,8,3,6,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb26250252712930f2c518828c2),(1,p 0x19659252812938d24418820c2),(1,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step47510 : Forces 13 101 9 [4,1,0,0,7,0,3,6,8,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step47511 : Forces 13 101 9 [4,1,0,0,7,0,3,6,0,8,0,2] [] Required := by
  refine priced 10001 [(714,p 0x64c5a8c96940a49c990628f2c518828c2),(715,p 0x64c5a8a92940949c88e628b24418818c2),(2142,p 0x5ad6)] ?_
  decide +kernel

theorem step250086 : Forces 13 101 12 [4,1,0,0,7,0,3,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step250087 : Forces 13 101 12 [4,1,11,0,7,0,3,6,0,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step250088 : Forces 13 101 12 [4,1,0,11,7,0,3,6,0,0,8,2] [] Required := by
  refine priced 9999 [(112,p 0x1964c4a0624e4c831441882c518828c2),(787,p 0x1964a4a0524e4c831441882c518828c2),(112,p 0x1964a4a0524e4c831439882c518828c2),(450,p 0x1525290e18c4)] ?_
  decide +kernel

theorem step250089 : Forces 13 101 12 [4,1,0,0,7,11,3,6,0,0,8,2] [] Required := by
  refine priced 9993 [(370,p 0x1964c4a0624e312618929344818838c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step250090 : Forces 13 101 12 [4,1,0,0,7,0,3,6,11,0,8,2] [] Required := by
  refine priced 9999 [(638,p 0x19314918a40c51ca9262912c518828c2),(213,p 0x19314914a40a51c99262912c518828c2)] ?_
  decide +kernel

theorem step347073 : Forces 13 101 13 [4,1,0,0,7,0,3,6,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step431580 : Forces 13 101 15 [4,1,12,0,7,0,3,6,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step431581 : Forces 13 101 15 [4,1,12,14,7,0,3,6,0,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step431582 : Forces 13 101 15 [4,1,12,0,7,14,3,6,0,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step431583 : Forces 13 101 15 [4,1,12,0,7,0,3,6,14,11,8,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831478a41852082902),(417,p 0x1120c5162906)] ?_
  decide +kernel

theorem step402896 : Forces 13 101 14 [4,1,12,0,7,0,3,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step431580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431581⟩, True.intro⟩, step431582⟩, True.intro⟩, True.intro⟩, step431583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347074 : Forces 13 101 13 [4,1,12,0,7,0,3,6,0,11,8,2] [] Required := by
  refine advance 1 3 ?_ step402896
  decide +kernel

theorem step347075 : Forces 13 101 13 [4,1,0,12,7,0,3,6,0,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step347076 : Forces 13 101 13 [4,1,0,0,7,12,3,6,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step347077 : Forces 13 101 13 [4,1,0,0,7,0,3,6,12,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step250091 : Forces 13 101 12 [4,1,0,0,7,0,3,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step347073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347074⟩, step347075⟩, True.intro⟩, step347076⟩, True.intro⟩, True.intro⟩, step347077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163315 : Forces 13 101 11 [4,1,0,0,7,0,3,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step250086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250087⟩, step250088⟩, True.intro⟩, step250089⟩, True.intro⟩, True.intro⟩, step250090⟩, step250091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97425 : Forces 13 101 10 [4,1,0,0,7,0,3,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step163315
  decide +kernel

theorem step47512 : Forces 13 101 9 [4,1,0,0,7,0,3,6,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step97425
  decide +kernel

theorem step20732 : Forces 13 101 8 [4,1,0,0,7,0,3,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step47506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47507⟩, step47508⟩, True.intro⟩, step47509⟩, True.intro⟩, True.intro⟩, step47510⟩, step47511⟩, step47512⟩, True.intro⟩
  decide +kernel

theorem step20733 : Forces 13 101 8 [4,1,0,0,0,7,3,6,0,0,0,2] [] Required := by
  refine priced 9999 [(123,p 0xcb2c98940b49c524c4d134618830c2),(741,p 0xcb2b94940949c4a4c44d24418820c2),(371,p 0x65954a4a04a4e3cd24418820c2),(617,p 0x32ca64a5034b1c318818c2),(370,p 0x5ca5282108)] ?_
  decide +kernel

theorem step20734 : Forces 13 101 8 [4,1,0,0,0,0,3,6,7,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0xcb26292314816a3934d12c518828c2),(277,p 0xcb26292314816a39344d2c518828c2),(834,p 0xc94a50f2c91c318818c2),(555,p 0xb5ac2108)] ?_
  decide +kernel

theorem step47513 : Forces 13 101 9 [4,1,0,0,0,0,3,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step47514 : Forces 13 101 9 [4,1,8,0,0,0,3,6,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 9 ?_
  decide +kernel

theorem step47515 : Forces 13 101 9 [4,1,0,8,0,0,3,6,0,7,0,2] [] Required := by
  refine priced 10001 [(185,p 0x64c5a8c98940c49caa241482c518828c2),(556,p 0x64c5a8c94940a49c9a241482c518828c2),(185,p 0x64c5a8a94940949c89e294824418820c2),(185,p 0x64c5a8a94940949c89a294824418820c2),(185,p 0x3262d45494a089a294824418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step47516 : Forces 13 101 9 [4,1,0,0,8,0,3,6,0,7,0,2] [] Required := by
  refine priced 10001 [(714,p 0x64c5a8c96940a49c990628f2c518828c2),(715,p 0x64c5a8a92940949c88e628b24418818c2),(2142,p 0x5ad6)] ?_
  decide +kernel

theorem step47517 : Forces 13 101 9 [4,1,0,0,0,8,3,6,0,7,0,2] [] Required := by
  refine priced 9996 [(312,p 0x64c5a8c98940c49c624c4d13c718830c2),(235,p 0x64c5a8c94940949c4a4c44d24418820c2),(703,p 0x19316a2a4a503cb24418818c2),(234,p 0x19316a2a4a503491c318818c2),(547,p 0xc5ac2108)] ?_
  decide +kernel

theorem step47518 : Forces 13 101 9 [4,1,0,0,0,0,3,6,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step47519 : Forces 13 101 9 [4,1,0,0,0,0,3,6,0,7,8,2] [] Required := by
  refine priced 9999 [(714,p 0x1931281893934512c518828c2),(715,p 0x12948f2cb1c318818c2),(714,p 0x79648e18c4)] ?_
  decide +kernel

theorem step20735 : Forces 13 101 8 [4,1,0,0,0,0,3,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step47513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47514⟩, step47515⟩, step47516⟩, step47517⟩, True.intro⟩, True.intro⟩, step47518⟩, True.intro⟩, step47519⟩, True.intro⟩
  decide +kernel

theorem step20736 : Forces 13 101 8 [4,1,0,0,0,0,3,6,0,0,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step9253 : Forces 13 101 7 [4,1,0,0,0,0,3,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step20729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20730⟩, step20731⟩, step20732⟩, step20733⟩, True.intro⟩, True.intro⟩, step20734⟩, step20735⟩, step20736⟩, True.intro⟩
  decide +kernel

theorem step20737 : Forces 13 101 8 [4,1,0,0,0,0,3,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step20738 : Forces 13 101 8 [4,1,7,0,0,0,3,0,6,0,0,2] [] Required := by
  refine priced 10001 [(556,p 0xcb2629254a41c9a268a41852082902),(555,p 0xcb2629254941c89e58a41852082102),(1111,p 0xc94a5084207962108),(556,p 0x32529421081a294a)] ?_
  decide +kernel

theorem step20739 : Forces 13 101 8 [4,1,0,7,0,0,3,0,6,0,0,2] [] Required := by
  refine priced 9999 [(370,p 0xcb262925ca41c9a239482c518828c2),(371,p 0xcb2629254a41c99e39482c518828c2),(185,p 0xcb2629254a41c99e394824418820c2),(370,p 0xcb262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step47520 : Forces 13 101 9 [4,1,0,0,7,0,3,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step47521 : Forces 13 101 9 [4,1,8,0,7,0,3,0,6,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x65931492a520e4c831478a41852082902),(715,p 0x32c98a493250722398a2c420c2104),(1428,p 0x5ad6)] ?_
  decide +kernel

theorem step47522 : Forces 13 101 9 [4,1,0,8,7,0,3,0,6,0,0,2] [] Required := by
  refine priced 10001 [(90,p 0x659314932620e54931449883c718830c2),(451,p 0x659314932520e4c831439882c518828c2),(585,p 0x65931492a4a0e44731439882c518820c2),(225,p 0x64a528318c)] ?_
  decide +kernel

theorem step47523 : Forces 13 101 9 [4,1,0,0,7,8,3,0,6,0,0,2] [] Required := by
  refine priced 33 [(1,p 0x659314932620e29061282913c718838c2),(3,p 0x32c98a493250710830d24418818c2),(1,p 0x1954a52489083891c318818c2)] ?_
  decide +kernel

theorem step47524 : Forces 13 101 9 [4,1,0,0,7,0,3,8,6,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step47525 : Forces 13 101 9 [4,1,0,0,7,0,3,0,6,8,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c890628f2c518828c2),(834,p 0x64c5a862d24c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step97426 : Forces 13 101 10 [4,1,0,0,7,0,3,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step97427 : Forces 13 101 10 [4,1,9,0,7,0,3,0,6,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97428 : Forces 13 101 10 [4,1,0,9,7,0,3,0,6,0,8,2] [] Required := by
  refine priced 9997 [(238,p 0x19314932520e4c831439882c518828c2),(238,p 0x1931492a520e4c831439882c518828c2),(238,p 0x1931492a520e4c831439882c518820c2),(238,p 0x1931492a4a0e4c831439882c518820c2),(238,p 0x1931492a4a0e3c731439882c518820c2),(477,p 0x5294)] ?_
  decide +kernel

theorem step250092 : Forces 13 101 12 [4,1,0,0,7,9,3,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250093 : Forces 13 101 12 [4,1,11,0,7,9,3,0,6,0,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step250094 : Forces 13 101 12 [4,1,0,11,7,9,3,0,6,0,8,2] [] Required := by
  refine priced 10002 [(714,p 0x64c524a948389418420a2c518820c2),(715,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step250095 : Forces 13 101 12 [4,1,0,0,7,9,3,11,6,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step250096 : Forces 13 101 12 [4,1,0,0,7,9,3,0,6,11,8,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step163316 : Forces 13 101 11 [4,1,0,0,7,9,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step250092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250093⟩, step250094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250095⟩, True.intro⟩, step250096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97429 : Forces 13 101 10 [4,1,0,0,7,9,3,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step163316
  decide +kernel

theorem step97430 : Forces 13 101 10 [4,1,0,0,7,0,3,9,6,0,8,2] [] Required := by
  refine priced 10004 [(417,p 0x19314918a40c51c992628f2c518828c2),(208,p 0x19314914a40a51c992628f2c518828c2),(417,p 0x19314914a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step97431 : Forces 13 101 10 [4,1,0,0,7,0,3,0,6,9,8,2] [] Required := by
  refine priced 11 [(1,p 0x54a41c88e628f2c518820c2),(1,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step47526 : Forces 13 101 9 [4,1,0,0,7,0,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step97426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97427⟩, step97428⟩, True.intro⟩, step97429⟩, True.intro⟩, step97430⟩, True.intro⟩, step97431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20740 : Forces 13 101 8 [4,1,0,0,7,0,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step47520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47521⟩, step47522⟩, True.intro⟩, step47523⟩, True.intro⟩, step47524⟩, True.intro⟩, step47525⟩, step47526⟩, True.intro⟩
  decide +kernel

theorem step20741 : Forces 13 101 8 [4,1,0,0,0,7,3,0,6,0,0,2] [] Required := by
  refine priced 10003 [(625,p 0xcb2629254941c4a0c44f2c518820c2),(313,p 0xcb262924c941c4a0c3cd24418820c2),(625,p 0xcb262924c941c420c3cb24418818c2),(312,p 0xc5ac294a)] ?_
  decide +kernel

theorem step20742 : Forces 13 101 8 [4,1,0,0,0,0,3,7,6,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0xcb26292314816a3934d12c518828c2),(277,p 0xcb26292314816a39344d2c518828c2),(834,p 0xc94a50f2c91c318818c2),(555,p 0xb5ac2108)] ?_
  decide +kernel

theorem step20743 : Forces 13 101 8 [4,1,0,0,0,0,3,0,6,7,0,2] [] Required := by
  refine priced 10002 [(143,p 0xc98b50c5a4c98839554f3c718838c2),(286,p 0xc98b50c5a4a9483913cd24418820c2),(714,p 0xc98b50c5a4a92838f3cd24418820c2),(286,p 0xc98b50c5a4a92838f3cd24418818c2),(142,p 0xc98b50c5a4a92838f3cb1c318818c2)] ?_
  decide +kernel

theorem step47527 : Forces 13 101 9 [4,1,0,0,0,0,3,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step47528 : Forces 13 101 9 [4,1,8,0,0,0,3,0,6,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47529 : Forces 13 101 9 [4,1,0,8,0,0,3,0,6,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x32629254a41c99e39482c518820c2)] ?_
  decide +kernel

theorem step163317 : Forces 13 101 11 [4,1,0,0,8,0,3,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step347078 : Forces 13 101 13 [4,1,10,0,8,0,3,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step347079 : Forces 13 101 13 [4,1,10,12,8,0,3,0,6,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step347080 : Forces 13 101 13 [4,1,10,0,8,12,3,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step347081 : Forces 13 101 13 [4,1,10,0,8,0,3,12,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step347082 : Forces 13 101 13 [4,1,10,0,8,0,3,0,6,12,7,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step250097 : Forces 13 101 12 [4,1,10,0,8,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step347078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347079⟩, True.intro⟩, step347080⟩, True.intro⟩, step347081⟩, True.intro⟩, step347082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163318 : Forces 13 101 11 [4,1,10,0,8,0,3,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step250097
  decide +kernel

theorem step250098 : Forces 13 101 12 [4,1,0,10,8,0,3,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step250099 : Forces 13 101 12 [4,1,11,10,8,0,3,0,6,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step250100 : Forces 13 101 12 [4,1,0,10,8,11,3,0,6,0,7,2] [] Required := by
  refine priced 10002 [(714,p 0x64c524a948389418420a2c518820c2),(715,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step250101 : Forces 13 101 12 [4,1,0,10,8,0,3,11,6,0,7,2] [] Required := by
  refine priced 20 [(2,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x18c60e18c4),(1,p 0x318c)] ?_
  decide +kernel

theorem step250102 : Forces 13 101 12 [4,1,0,10,8,0,3,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step163319 : Forces 13 101 11 [4,1,0,10,8,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step250098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250099⟩, True.intro⟩, True.intro⟩, step250100⟩, True.intro⟩, step250101⟩, True.intro⟩, step250102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250103 : Forces 13 101 12 [4,1,0,0,8,10,3,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step431584 : Forces 13 101 15 [4,1,11,0,8,10,3,0,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431585 : Forces 13 101 15 [4,1,11,14,8,10,3,0,6,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step444260 : Forces 13 101 16 [4,1,11,0,8,10,3,14,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444261 : Forces 13 101 16 [4,1,11,15,8,10,3,14,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step444262 : Forces 13 101 16 [4,1,11,0,8,10,3,14,6,15,7,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step431586 : Forces 13 101 15 [4,1,11,0,8,10,3,14,6,0,7,2] [] Required := by
  refine splitGap ?_ step444260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431587 : Forces 13 101 15 [4,1,11,0,8,10,3,0,6,14,7,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step402897 : Forces 13 101 14 [4,1,11,0,8,10,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step431584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431586⟩, True.intro⟩, step431587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347083 : Forces 13 101 13 [4,1,11,0,8,10,3,0,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step402897
  decide +kernel

theorem step250104 : Forces 13 101 12 [4,1,11,0,8,10,3,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step347083
  decide +kernel

theorem step250105 : Forces 13 101 12 [4,1,0,11,8,10,3,0,6,0,7,2] [] Required := by
  refine priced 10002 [(714,p 0x64c524a948389418420a2c518820c2),(715,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step250106 : Forces 13 101 12 [4,1,0,0,8,10,3,11,6,0,7,2] [] Required := by
  refine priced 9999 [(588,p 0x326292314814a39134618828c2),(588,p 0xc94a48b1c318818c2),(589,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step250107 : Forces 13 101 12 [4,1,0,0,8,10,3,0,6,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step163320 : Forces 13 101 11 [4,1,0,0,8,10,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step250103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250104⟩, step250105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250106⟩, True.intro⟩, step250107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163321 : Forces 13 101 11 [4,1,0,0,8,0,3,10,6,0,7,2] [] Required := by
  refine priced 10000 [(333,p 0x19314918a40c51c992628f2c518828c2),(667,p 0x19314916a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step163322 : Forces 13 101 11 [4,1,0,0,8,0,3,0,6,10,7,2] [] Required := by
  refine priced 8 [(1,p 0x4c941c78e628b24418818c2),(1,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step97432 : Forces 13 101 10 [4,1,0,0,8,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step163317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163318⟩, step163319⟩, True.intro⟩, step163320⟩, True.intro⟩, step163321⟩, True.intro⟩, step163322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47530 : Forces 13 101 9 [4,1,0,0,8,0,3,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97432
  decide +kernel

theorem step163323 : Forces 13 101 11 [4,1,0,0,0,8,3,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step163324 : Forces 13 101 11 [4,1,10,0,0,8,3,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step163325 : Forces 13 101 11 [4,1,0,10,0,8,3,0,6,0,7,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e25061e39482c518820c2),(715,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step347084 : Forces 13 101 13 [4,1,0,0,10,8,3,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step431588 : Forces 13 101 15 [4,1,12,0,10,8,3,0,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step444263 : Forces 13 101 16 [4,1,12,14,10,8,3,0,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444264 : Forces 13 101 16 [4,1,12,14,10,8,3,15,6,0,7,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step444265 : Forces 13 101 16 [4,1,12,14,10,8,3,0,6,15,7,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step431589 : Forces 13 101 15 [4,1,12,14,10,8,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step444263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444264⟩, True.intro⟩, step444265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431590 : Forces 13 101 15 [4,1,12,0,10,8,3,14,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step431591 : Forces 13 101 15 [4,1,12,0,10,8,3,0,6,14,7,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step402898 : Forces 13 101 14 [4,1,12,0,10,8,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step431588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431590⟩, True.intro⟩, step431591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347085 : Forces 13 101 13 [4,1,12,0,10,8,3,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step402898
  decide +kernel

theorem step347086 : Forces 13 101 13 [4,1,0,12,10,8,3,0,6,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c24418820c2)] ?_
  decide +kernel

theorem step347087 : Forces 13 101 13 [4,1,0,0,10,8,3,12,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step347088 : Forces 13 101 13 [4,1,0,0,10,8,3,0,6,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step250108 : Forces 13 101 12 [4,1,0,0,10,8,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step347084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347085⟩, step347086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347087⟩, True.intro⟩, step347088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163326 : Forces 13 101 11 [4,1,0,0,10,8,3,0,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step250108
  decide +kernel

theorem step163327 : Forces 13 101 11 [4,1,0,0,0,8,3,10,6,0,7,2] [] Required := by
  refine priced 10000 [(133,p 0xc98a48c520528e4d134618830c2),(1067,p 0x64c524529044d24418820c2),(267,p 0x3252923cd24418820c2),(133,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step163328 : Forces 13 101 11 [4,1,0,0,0,8,3,0,6,10,7,2] [] Required := by
  refine priced 10000 [(370,p 0x54941c4a0c3cd24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(371,p 0x4c941c420c3cd1c318818c2)] ?_
  decide +kernel

theorem step97433 : Forces 13 101 10 [4,1,0,0,0,8,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step163323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163324⟩, step163325⟩, step163326⟩, True.intro⟩, True.intro⟩, step163327⟩, True.intro⟩, step163328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47531 : Forces 13 101 9 [4,1,0,0,0,8,3,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97433
  decide +kernel

theorem step47532 : Forces 13 101 9 [4,1,0,0,0,0,3,8,6,0,7,2] [] Required := by
  refine priced 99 [(1,p 0x326292314818a3954d12c518828c2),(8,p 0x326292314814a39344f2c518828c2),(6,p 0x14a50f2c91c318818c2),(1,p 0x7962108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step47533 : Forces 13 101 9 [4,1,0,0,0,0,3,0,6,8,7,2] [] Required := by
  refine priced 10000 [(556,p 0xa9483913cd24418820c2),(555,p 0x99283913cd24418820c2),(1111,p 0x990838f34b1c318818c2),(1111,p 0x162108)] ?_
  decide +kernel

theorem step20744 : Forces 13 101 8 [4,1,0,0,0,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step47527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47528⟩, step47529⟩, step47530⟩, step47531⟩, True.intro⟩, step47532⟩, True.intro⟩, step47533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9254 : Forces 13 101 7 [4,1,0,0,0,0,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step20737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20738⟩, step20739⟩, step20740⟩, step20741⟩, True.intro⟩, step20742⟩, True.intro⟩, step20743⟩, step20744⟩, True.intro⟩
  decide +kernel

end Pure13L101
