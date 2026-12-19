import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20609 : Forces 13 101 8 [4,1,0,0,3,0,0,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step20610 : Forces 13 101 8 [4,1,7,0,3,0,0,6,0,0,0,2] [] Required := by
  refine priced 9999 [(123,p 0xcb2c9694154c831468a41852082902),(494,p 0xcb2c96941344831468a41852082902),(494,p 0xcb2c94941344831468a41852082902),(617,p 0x195494a489a318a),(124,p 0x195494a479a318a),(617,p 0x65525291e318c)] ?_
  decide +kernel

theorem step20611 : Forces 13 101 8 [4,1,0,7,3,0,0,6,0,0,0,2] [] Required := by
  refine priced 20 [(1,p 0xcb2c9894154c8314418834618828c2),(1,p 0xcb2c98941344831439882c518828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step20612 : Forces 13 101 8 [4,1,0,0,3,7,0,6,0,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0xcb2c98941524e612728f34618828c2),(715,p 0x6594c94a088e730b1c318818c2),(714,p 0x325294)] ?_
  decide +kernel

theorem step47320 : Forces 13 101 9 [4,1,0,0,3,0,7,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step47321 : Forces 13 101 9 [4,1,8,0,3,0,7,6,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step47322 : Forces 13 101 9 [4,1,0,8,3,0,7,6,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0x65964c4a05a4e4c831441882c518828c2),(222,p 0x65964b4a0524e44831441882c518828c2),(445,p 0x65964a4a0524e44831441882c518828c2),(222,p 0x65964a4a0524e44831439882c518828c2),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step47323 : Forces 13 101 9 [4,1,0,0,3,8,7,6,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step47324 : Forces 13 101 9 [4,1,0,0,3,0,7,6,8,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step97187 : Forces 13 101 10 [4,1,0,0,3,0,7,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step97188 : Forces 13 101 10 [4,1,9,0,3,0,7,6,0,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x3262d454a4a04a4e44831458a41852082102),(3,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step97189 : Forces 13 101 10 [4,1,0,9,3,0,7,6,0,8,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step97190 : Forces 13 101 10 [4,1,0,0,3,9,7,6,0,8,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97191 : Forces 13 101 10 [4,1,0,0,3,0,7,6,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step162963 : Forces 13 101 11 [4,1,0,0,3,0,7,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step162964 : Forces 13 101 11 [4,1,10,0,3,0,7,6,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step162965 : Forces 13 101 11 [4,1,0,10,3,0,7,6,0,8,9,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step162966 : Forces 13 101 11 [4,1,0,0,3,10,7,6,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step162967 : Forces 13 101 11 [4,1,0,0,3,0,7,6,10,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step97192 : Forces 13 101 10 [4,1,0,0,3,0,7,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step162963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162964⟩, step162965⟩, True.intro⟩, step162966⟩, True.intro⟩, True.intro⟩, step162967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47325 : Forces 13 101 9 [4,1,0,0,3,0,7,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step97187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97188⟩, step97189⟩, True.intro⟩, step97190⟩, True.intro⟩, True.intro⟩, step97191⟩, True.intro⟩, step97192⟩, True.intro⟩
  decide +kernel

theorem step97193 : Forces 13 101 10 [4,1,0,0,3,0,7,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step97194 : Forces 13 101 10 [4,1,9,0,3,0,7,6,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97195 : Forces 13 101 10 [4,1,0,9,3,0,7,6,0,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x1964c4a0524e4c8314418834618828c2),(1,p 0x1964c4a04a4e44831439882c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step97196 : Forces 13 101 10 [4,1,0,0,3,9,7,6,0,0,8,2] [] Required := by
  refine priced 10002 [(244,p 0x1964c4a0624e312614929344818838c2),(244,p 0x1964c4a0524e25261292912c518828c2),(1219,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step97197 : Forces 13 101 10 [4,1,0,0,3,0,7,6,9,0,8,2] [] Required := by
  refine priced 20 [(2,p 0x19314918a40a51c992628f2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step249526 : Forces 13 101 12 [4,1,0,0,3,0,7,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step249527 : Forces 13 101 12 [4,1,11,0,3,0,7,6,0,9,8,2] [] Required := by
  refine priced 10000 [(769,p 0x64b4a0524e44831468a41852082902),(1539,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step249528 : Forces 13 101 12 [4,1,0,11,3,0,7,6,0,9,8,2] [] Required := by
  refine priced 9996 [(172,p 0x64c4a0524e4c831441882c518828c2),(862,p 0x64b4a0524e44831439882c518828c2),(345,p 0x12948f1cc50e18c4)] ?_
  decide +kernel

theorem step249529 : Forces 13 101 12 [4,1,0,0,3,11,7,6,0,9,8,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step249530 : Forces 13 101 12 [4,1,0,0,3,0,7,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step162968 : Forces 13 101 11 [4,1,0,0,3,0,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step249526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249527⟩, step249528⟩, True.intro⟩, step249529⟩, True.intro⟩, True.intro⟩, step249530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97198 : Forces 13 101 10 [4,1,0,0,3,0,7,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step162968
  decide +kernel

theorem step47326 : Forces 13 101 9 [4,1,0,0,3,0,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step97193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97194⟩, step97195⟩, True.intro⟩, step97196⟩, True.intro⟩, True.intro⟩, step97197⟩, step97198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20613 : Forces 13 101 8 [4,1,0,0,3,0,7,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step47320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47321⟩, step47322⟩, True.intro⟩, step47323⟩, True.intro⟩, True.intro⟩, step47324⟩, step47325⟩, step47326⟩, True.intro⟩
  decide +kernel

theorem step20614 : Forces 13 101 8 [4,1,0,0,3,0,0,6,7,0,0,2] [] Required := by
  refine priced 10000 [(270,p 0xcb2629231482a992628f34618830c2),(451,p 0xcb2629231482a992628d2c518828c2),(270,p 0xcb2629231482a990628d2c518828c2),(90,p 0x64a52879a318a1c318818c2),(90,p 0xb5ac318c)] ?_
  decide +kernel

theorem step47327 : Forces 13 101 9 [4,1,0,0,3,0,0,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step47328 : Forces 13 101 9 [4,1,8,0,3,0,0,6,0,7,0,2] [] Required := by
  refine priced 10000 [(222,p 0x64c5a8c9894154c831468a41852082902),(445,p 0x64c5a8c98941544831468a41852082902),(444,p 0x64c5a8c94941344831468a41852082902),(333,p 0xc5ac89a318a),(667,p 0xc5ac79a318a)] ?_
  decide +kernel

theorem step47329 : Forces 13 101 9 [4,1,0,8,3,0,0,6,0,7,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c989415448314418834618828c2),(1,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x316b1e318c)] ?_
  decide +kernel

theorem step47330 : Forces 13 101 9 [4,1,0,0,3,8,0,6,0,7,0,2] [] Required := by
  refine priced 10003 [(667,p 0x64c5a8c98941524e612728f34618830c2),(666,p 0x64c5a8a9294111ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step97199 : Forces 13 101 10 [4,1,0,0,3,0,8,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step97200 : Forces 13 101 10 [4,1,9,0,3,0,8,6,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step97201 : Forces 13 101 10 [4,1,0,9,3,0,8,6,0,7,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step97202 : Forces 13 101 10 [4,1,0,0,3,9,8,6,0,7,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97203 : Forces 13 101 10 [4,1,0,0,3,0,8,6,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step162969 : Forces 13 101 11 [4,1,0,0,3,0,8,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step162970 : Forces 13 101 11 [4,1,10,0,3,0,8,6,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step162971 : Forces 13 101 11 [4,1,0,10,3,0,8,6,0,7,9,2] [] Required := by
  refine priced 99 [(5,p 0x64c4a0524e4c831439882c518828c2),(6,p 0x64a4a04a4e44831439882c518828c2),(2,p 0x25291e318a)] ?_
  decide +kernel

theorem step162972 : Forces 13 101 11 [4,1,0,0,3,10,8,6,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step162973 : Forces 13 101 11 [4,1,0,0,3,0,8,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step97204 : Forces 13 101 10 [4,1,0,0,3,0,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step162969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162970⟩, step162971⟩, True.intro⟩, step162972⟩, True.intro⟩, True.intro⟩, step162973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47331 : Forces 13 101 9 [4,1,0,0,3,0,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step97199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97200⟩, step97201⟩, True.intro⟩, step97202⟩, True.intro⟩, True.intro⟩, step97203⟩, True.intro⟩, step97204⟩, True.intro⟩
  decide +kernel

theorem step47332 : Forces 13 101 9 [4,1,0,0,3,0,0,6,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step97205 : Forces 13 101 10 [4,1,0,0,3,0,0,6,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step97206 : Forces 13 101 10 [4,1,9,0,3,0,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97207 : Forces 13 101 10 [4,1,0,9,3,0,0,6,0,7,8,2] [] Required := by
  refine priced 20 [(1,p 0xc9894154c8314418834618828c2),(1,p 0xc98941344831439882c518828c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step249531 : Forces 13 101 12 [4,1,0,0,3,9,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step249532 : Forces 13 101 12 [4,1,11,0,3,9,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step249533 : Forces 13 101 12 [4,1,0,11,3,9,0,6,0,7,8,2] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0992730839441c834618830c2),(1667,p 0x94a439ce)] ?_
  decide +kernel

theorem step249534 : Forces 13 101 12 [4,1,0,0,3,9,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step249535 : Forces 13 101 12 [4,1,0,0,3,9,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step162974 : Forces 13 101 11 [4,1,0,0,3,9,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step249531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249532⟩, step249533⟩, True.intro⟩, True.intro⟩, step249534⟩, True.intro⟩, step249535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97208 : Forces 13 101 10 [4,1,0,0,3,9,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step162974
  decide +kernel

theorem step97209 : Forces 13 101 10 [4,1,0,0,3,0,9,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step97210 : Forces 13 101 10 [4,1,0,0,3,0,0,6,9,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step47333 : Forces 13 101 9 [4,1,0,0,3,0,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step97205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97206⟩, step97207⟩, True.intro⟩, step97208⟩, step97209⟩, True.intro⟩, step97210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20615 : Forces 13 101 8 [4,1,0,0,3,0,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step47327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47328⟩, step47329⟩, True.intro⟩, step47330⟩, step47331⟩, True.intro⟩, step47332⟩, True.intro⟩, step47333⟩, True.intro⟩
  decide +kernel

theorem step47334 : Forces 13 101 9 [4,1,0,0,3,0,0,6,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step47335 : Forces 13 101 9 [4,1,8,0,3,0,0,6,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47336 : Forces 13 101 9 [4,1,0,8,3,0,0,6,0,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x32c9894134c831439882c518828c2),(741,p 0x32c96941344831439882c518828c2),(370,p 0x1725291e318c)] ?_
  decide +kernel

theorem step162975 : Forces 13 101 11 [4,1,0,0,3,8,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step162976 : Forces 13 101 11 [4,1,10,0,3,8,0,6,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step162977 : Forces 13 101 11 [4,1,0,10,3,8,0,6,0,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step162978 : Forces 13 101 11 [4,1,0,0,3,8,10,6,0,0,7,2] [] Required := by
  refine priced 10007 [(213,p 0x1964c4a0624e31261492933c718838c2),(213,p 0x1964c4a0624e29261292933c718830c2),(1276,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step162979 : Forces 13 101 11 [4,1,0,0,3,8,0,6,10,0,7,2] [] Required := by
  refine priced 10000 [(714,p 0x19314918a41524e612728f34618828c2),(715,p 0x64a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step346605 : Forces 13 101 13 [4,1,0,0,3,8,0,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step346606 : Forces 13 101 13 [4,1,12,0,3,8,0,6,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step346607 : Forces 13 101 13 [4,1,0,12,3,8,0,6,0,10,7,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step346608 : Forces 13 101 13 [4,1,0,0,3,8,12,6,0,10,7,2] [] Required := by
  refine priced 9999 [(588,p 0x64c4a0524e252612929134618828c2),(588,p 0xa92940b1c318818c2),(589,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step402697 : Forces 13 101 14 [4,1,0,0,3,8,0,6,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step402698 : Forces 13 101 14 [4,1,13,0,3,8,0,6,12,10,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step402699 : Forces 13 101 14 [4,1,0,13,3,8,0,6,12,10,7,2] [] Required := by
  refine priced 9996 [(208,p 0xc94730939441c834618830c2),(625,p 0xa92730939439c834618830c2)] ?_
  decide +kernel

theorem step402700 : Forces 13 101 14 [4,1,0,0,3,8,13,6,12,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step346609 : Forces 13 101 13 [4,1,0,0,3,8,0,6,12,10,7,2] [] Required := by
  refine splitGap ?_ step402697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402698⟩, step402699⟩, True.intro⟩, True.intro⟩, step402700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249536 : Forces 13 101 12 [4,1,0,0,3,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step346605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346606⟩, step346607⟩, True.intro⟩, True.intro⟩, step346608⟩, True.intro⟩, step346609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162980 : Forces 13 101 11 [4,1,0,0,3,8,0,6,0,10,7,2] [] Required := by
  refine advance 4 6 ?_ step249536
  decide +kernel

theorem step97211 : Forces 13 101 10 [4,1,0,0,3,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step162975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162976⟩, step162977⟩, True.intro⟩, True.intro⟩, step162978⟩, True.intro⟩, step162979⟩, step162980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47337 : Forces 13 101 9 [4,1,0,0,3,8,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97211
  decide +kernel

theorem step162981 : Forces 13 101 11 [4,1,0,0,3,0,8,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step346610 : Forces 13 101 13 [4,1,10,0,3,0,8,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step346611 : Forces 13 101 13 [4,1,10,12,3,0,8,6,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step346612 : Forces 13 101 13 [4,1,10,0,3,12,8,6,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step402701 : Forces 13 101 14 [4,1,10,0,3,0,8,6,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step402702 : Forces 13 101 14 [4,1,10,13,3,0,8,6,12,0,7,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step402703 : Forces 13 101 14 [4,1,10,0,3,13,8,6,12,0,7,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40a51c78c41862083102),(2308,p 0x5294)] ?_
  decide +kernel

theorem step402704 : Forces 13 101 14 [4,1,10,0,3,0,8,6,12,13,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step346613 : Forces 13 101 13 [4,1,10,0,3,0,8,6,12,0,7,2] [] Required := by
  refine splitGap ?_ step402701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402702⟩, True.intro⟩, step402703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402705 : Forces 13 101 14 [4,1,10,0,3,0,8,6,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step402706 : Forces 13 101 14 [4,1,10,13,3,0,8,6,0,12,7,2] [] Required := by
  refine priced 10003 [(571,p 0x64c4a0524e4483143188),(858,p 0x54a4a04a4e4483143188)] ?_
  decide +kernel

theorem step402707 : Forces 13 101 14 [4,1,10,0,3,13,8,6,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step402708 : Forces 13 101 14 [4,1,10,0,3,0,8,6,13,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step346614 : Forces 13 101 13 [4,1,10,0,3,0,8,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step402705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402706⟩, True.intro⟩, step402707⟩, True.intro⟩, True.intro⟩, step402708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249537 : Forces 13 101 12 [4,1,10,0,3,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step346610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step346611⟩, True.intro⟩, step346612⟩, True.intro⟩, True.intro⟩, step346613⟩, step346614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162982 : Forces 13 101 11 [4,1,10,0,3,0,8,6,0,0,7,2] [] Required := by
  refine advance 1 3 ?_ step249537
  decide +kernel

theorem step162983 : Forces 13 101 11 [4,1,0,10,3,0,8,6,0,0,7,2] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step162984 : Forces 13 101 11 [4,1,0,0,3,10,8,6,0,0,7,2] [] Required := by
  refine priced 10007 [(213,p 0x1964c4a0624e31261492933c718838c2),(213,p 0x1964c4a0624e29261292933c718830c2),(1276,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step162985 : Forces 13 101 11 [4,1,0,0,3,0,8,6,10,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0x631848e18c4)] ?_
  decide +kernel

theorem step249538 : Forces 13 101 12 [4,1,0,0,3,0,8,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step249539 : Forces 13 101 12 [4,1,11,0,3,0,8,6,0,10,7,2] [] Required := by
  refine priced 10000 [(769,p 0x64b4a0524e44831468a41852082902),(1539,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step249540 : Forces 13 101 12 [4,1,0,11,3,0,8,6,0,10,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step249541 : Forces 13 101 12 [4,1,0,0,3,11,8,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step249542 : Forces 13 101 12 [4,1,0,0,3,0,8,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step162986 : Forces 13 101 11 [4,1,0,0,3,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step249538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249539⟩, step249540⟩, True.intro⟩, step249541⟩, True.intro⟩, True.intro⟩, step249542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97212 : Forces 13 101 10 [4,1,0,0,3,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step162981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162982⟩, step162983⟩, True.intro⟩, step162984⟩, True.intro⟩, True.intro⟩, step162985⟩, step162986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47338 : Forces 13 101 9 [4,1,0,0,3,0,8,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97212
  decide +kernel

theorem step47339 : Forces 13 101 9 [4,1,0,0,3,0,0,6,8,0,7,2] [] Required := by
  refine priced 10002 [(253,p 0x32629231482a992628f34618828c2),(506,p 0x32629231482a992628d2c518828c2),(254,p 0x326292314826990628d2c518828c2),(126,p 0x294a1e68c62891c318818c2),(127,p 0x318c)] ?_
  decide +kernel

theorem step162987 : Forces 13 101 11 [4,1,0,0,3,0,0,6,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step162988 : Forces 13 101 11 [4,1,10,0,3,0,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step162989 : Forces 13 101 11 [4,1,0,10,3,0,0,6,0,8,7,2] [] Required := by
  refine priced 20 [(1,p 0xc9894154c8314418834618828c2),(1,p 0xc98941344831439882c518828c2)] ?_
  decide +kernel

theorem step249543 : Forces 13 101 12 [4,1,0,0,3,10,0,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step249544 : Forces 13 101 12 [4,1,11,0,3,10,0,6,0,8,7,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0a90730839468c41862082902),(357,p 0xa92940839c2108),(1786,p 0x12948839c2108)] ?_
  decide +kernel

theorem step249545 : Forces 13 101 12 [4,1,0,11,3,10,0,6,0,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step249546 : Forces 13 101 12 [4,1,0,0,3,10,11,6,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step249547 : Forces 13 101 12 [4,1,0,0,3,10,0,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step162990 : Forces 13 101 11 [4,1,0,0,3,10,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step249543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249544⟩, step249545⟩, True.intro⟩, True.intro⟩, step249546⟩, True.intro⟩, step249547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249548 : Forces 13 101 12 [4,1,0,0,3,0,10,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step249549 : Forces 13 101 12 [4,1,11,0,3,0,10,6,0,8,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step249550 : Forces 13 101 12 [4,1,0,11,3,0,10,6,0,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step346615 : Forces 13 101 13 [4,1,0,0,3,11,10,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step346616 : Forces 13 101 13 [4,1,12,0,3,11,10,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346617 : Forces 13 101 13 [4,1,0,12,3,11,10,6,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step346618 : Forces 13 101 13 [4,1,0,0,3,11,10,6,12,8,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step249551 : Forces 13 101 12 [4,1,0,0,3,11,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step346615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346616⟩, step346617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249552 : Forces 13 101 12 [4,1,0,0,3,0,10,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step162991 : Forces 13 101 11 [4,1,0,0,3,0,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step249548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249549⟩, step249550⟩, True.intro⟩, step249551⟩, True.intro⟩, True.intro⟩, step249552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162992 : Forces 13 101 11 [4,1,0,0,3,0,0,6,10,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step97213 : Forces 13 101 10 [4,1,0,0,3,0,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step162987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162988⟩, step162989⟩, True.intro⟩, step162990⟩, step162991⟩, True.intro⟩, step162992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47340 : Forces 13 101 9 [4,1,0,0,3,0,0,6,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step97213
  decide +kernel

theorem step20616 : Forces 13 101 8 [4,1,0,0,3,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step47334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47335⟩, step47336⟩, True.intro⟩, step47337⟩, step47338⟩, True.intro⟩, step47339⟩, step47340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9234 : Forces 13 101 7 [4,1,0,0,3,0,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step20609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20610⟩, step20611⟩, True.intro⟩, step20612⟩, step20613⟩, True.intro⟩, step20614⟩, step20615⟩, step20616⟩, True.intro⟩
  decide +kernel

end Pure13L101
