import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24132 : Forces 13 101 9 [1,2,0,0,6,0,7,0,5,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step54078 : Forces 13 101 10 [1,2,8,0,6,0,7,0,5,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step54079 : Forces 13 101 10 [1,2,8,9,6,0,7,0,5,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step54080 : Forces 13 101 10 [1,2,8,0,6,9,7,0,5,0,0,4] [] Required := by
  refine priced 9997 [(526,p 0x32c98a4992d0714830941478e41872083902),(527,p 0xcae52924c841c2108),(1052,p 0x32a94a4884202108)] ?_
  decide +kernel

theorem step54081 : Forces 13 101 10 [1,2,8,0,6,0,7,9,5,0,0,4] [] Required := by
  refine priced 10000 [(270,p 0x32c98a48c5205a8e54931478a41852082902),(271,p 0x32c98a48c520528e4c931468a41852082902),(270,p 0x32c98a48a520528e4c931468a41852082902),(270,p 0x1964c52452904c831468a41852082902)] ?_
  decide +kernel

theorem step54082 : Forces 13 101 10 [1,2,8,0,6,0,7,0,5,9,0,4] [] Required := by
  refine priced 10002 [(357,p 0x3262d431692a520e4c831468a41852082902),(357,p 0x3262d431692a520e44731468a41852082902),(715,p 0x3262d431692a4a0e44731458841842082102),(1428,p 0xb5ac318c)] ?_
  decide +kernel

theorem step54083 : Forces 13 101 10 [1,2,8,0,6,0,7,0,5,0,9,4] [] Required := by
  refine priced 9 [(1,p 0x1931492a4a0e44731468a41852082902),(2,p 0x14a508420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step24133 : Forces 13 101 9 [1,2,8,0,6,0,7,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step54078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54079⟩, True.intro⟩, step54080⟩, True.intro⟩, step54081⟩, True.intro⟩, step54082⟩, step54083⟩, True.intro⟩
  decide +kernel

theorem step24134 : Forces 13 101 9 [1,2,0,8,6,0,7,0,5,0,0,4] [] Required := by
  refine priced 9999 [(833,p 0x65931492e520e4c831439882c518828c2),(278,p 0x65931492a4a0e44731439882c518828c2),(556,p 0x5ca528318c)] ?_
  decide +kernel

theorem step54084 : Forces 13 101 10 [1,2,0,0,6,8,7,0,5,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step54085 : Forces 13 101 10 [1,2,9,0,6,8,7,0,5,0,0,4] [] Required := by
  refine priced 9997 [(526,p 0x32c98a4992d0714830941478e41872083902),(527,p 0xcae52924c841c2108),(1052,p 0x32a94a4884202108)] ?_
  decide +kernel

theorem step54086 : Forces 13 101 10 [1,2,0,9,6,8,7,0,5,0,0,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step54087 : Forces 13 101 10 [1,2,0,0,6,8,7,9,5,0,0,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step54088 : Forces 13 101 10 [1,2,0,0,6,8,7,0,5,9,0,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step105015 : Forces 13 101 11 [1,2,0,0,6,8,7,0,5,0,9,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step105016 : Forces 13 101 11 [1,2,10,0,6,8,7,0,5,0,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step105017 : Forces 13 101 11 [1,2,0,10,6,8,7,0,5,0,9,4] [] Required := by
  refine priced 9 [(1,p 0x64c524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105018 : Forces 13 101 11 [1,2,0,0,6,8,7,10,5,0,9,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step105019 : Forces 13 101 11 [1,2,0,0,6,8,7,0,5,10,9,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step54089 : Forces 13 101 10 [1,2,0,0,6,8,7,0,5,0,9,4] [] Required := by
  refine splitGap ?_ step105015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105016⟩, step105017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105018⟩, True.intro⟩, step105019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24135 : Forces 13 101 9 [1,2,0,0,6,8,7,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step54084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54085⟩, step54086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54087⟩, True.intro⟩, step54088⟩, step54089⟩, True.intro⟩
  decide +kernel

theorem step24136 : Forces 13 101 9 [1,2,0,0,6,0,7,8,5,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x659314916a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step54090 : Forces 13 101 10 [1,2,0,0,6,0,7,0,5,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step54091 : Forces 13 101 10 [1,2,9,0,6,0,7,0,5,8,0,4] [] Required := by
  refine priced 10002 [(357,p 0x3262d431692a520e4c831468a41852082902),(357,p 0x3262d431692a520e44731468a41852082902),(715,p 0x3262d431692a4a0e44731458841842082102),(1428,p 0xb5ac318c)] ?_
  decide +kernel

theorem step54092 : Forces 13 101 10 [1,2,0,9,6,0,7,0,5,8,0,4] [] Required := by
  refine priced 9999 [(833,p 0x3262d431692e520e4c831439882c518828c2),(278,p 0x3262d431692a4a0e44731439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step105020 : Forces 13 101 11 [1,2,0,0,6,9,7,0,5,8,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step105021 : Forces 13 101 11 [1,2,10,0,6,9,7,0,5,8,0,4] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step105022 : Forces 13 101 11 [1,2,0,10,6,9,7,0,5,8,0,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step105023 : Forces 13 101 11 [1,2,0,0,6,9,7,10,5,8,0,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step105024 : Forces 13 101 11 [1,2,0,0,6,9,7,0,5,8,10,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step54093 : Forces 13 101 10 [1,2,0,0,6,9,7,0,5,8,0,4] [] Required := by
  refine splitGap ?_ step105020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105021⟩, step105022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105023⟩, True.intro⟩, True.intro⟩, step105024⟩, True.intro⟩
  decide +kernel

theorem step54094 : Forces 13 101 10 [1,2,0,0,6,0,7,9,5,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step54095 : Forces 13 101 10 [1,2,0,0,6,0,7,0,5,8,9,4] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step24137 : Forces 13 101 9 [1,2,0,0,6,0,7,0,5,8,0,4] [] Required := by
  refine splitGap ?_ step54090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54091⟩, step54092⟩, True.intro⟩, step54093⟩, True.intro⟩, step54094⟩, True.intro⟩, True.intro⟩, step54095⟩, True.intro⟩
  decide +kernel

theorem step54096 : Forces 13 101 10 [1,2,0,0,6,0,7,0,5,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step54097 : Forces 13 101 10 [1,2,9,0,6,0,7,0,5,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step54098 : Forces 13 101 10 [1,2,0,9,6,0,7,0,5,0,8,4] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step105025 : Forces 13 101 11 [1,2,0,0,6,9,7,0,5,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step105026 : Forces 13 101 11 [1,2,10,0,6,9,7,0,5,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105027 : Forces 13 101 11 [1,2,0,10,6,9,7,0,5,0,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step105028 : Forces 13 101 11 [1,2,0,0,6,9,7,10,5,0,8,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step105029 : Forces 13 101 11 [1,2,0,0,6,9,7,0,5,10,8,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step54099 : Forces 13 101 10 [1,2,0,0,6,9,7,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step105025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105026⟩, step105027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105028⟩, True.intro⟩, step105029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54100 : Forces 13 101 10 [1,2,0,0,6,0,7,9,5,0,8,4] [] Required := by
  refine priced 9999 [(714,p 0x19314918a40b51c992628f2c518828c2),(238,p 0x19314916a40a51c992628f2c518828c2),(477,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step105030 : Forces 13 101 11 [1,2,0,0,6,0,7,0,5,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step105031 : Forces 13 101 11 [1,2,10,0,6,0,7,0,5,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step170633 : Forces 13 101 12 [1,2,0,10,6,0,7,0,5,9,8,4] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step170634 : Forces 13 101 12 [1,2,11,10,6,0,7,0,5,9,8,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step170635 : Forces 13 101 12 [1,2,0,10,6,11,7,0,5,9,8,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step170636 : Forces 13 101 12 [1,2,0,10,6,0,7,11,5,9,8,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step105032 : Forces 13 101 11 [1,2,0,10,6,0,7,0,5,9,8,4] [] Required := by
  refine splitGap ?_ step170633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170634⟩, True.intro⟩, True.intro⟩, step170635⟩, True.intro⟩, step170636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105033 : Forces 13 101 11 [1,2,0,0,6,10,7,0,5,9,8,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step105034 : Forces 13 101 11 [1,2,0,0,6,0,7,10,5,9,8,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step54101 : Forces 13 101 10 [1,2,0,0,6,0,7,0,5,9,8,4] [] Required := by
  refine splitGap ?_ step105030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105031⟩, step105032⟩, True.intro⟩, step105033⟩, True.intro⟩, step105034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24138 : Forces 13 101 9 [1,2,0,0,6,0,7,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step54096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54097⟩, step54098⟩, True.intro⟩, step54099⟩, True.intro⟩, step54100⟩, True.intro⟩, step54101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10953 : Forces 13 101 8 [1,2,0,0,6,0,7,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step24132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24133⟩, step24134⟩, True.intro⟩, step24135⟩, True.intro⟩, step24136⟩, True.intro⟩, step24137⟩, step24138⟩, True.intro⟩
  decide +kernel

theorem step10954 : Forces 13 101 8 [1,2,0,0,6,0,0,7,5,0,0,4] [] Required := by
  refine priced 10002 [(236,p 0xcb2629231482ea92628f34618830c2),(40,p 0xcb2629231482ea92628d34618828c2),(236,p 0xcb2629231482a992628d34618828c2),(433,p 0xcb2629231482a990628d2c518828c2),(79,p 0xc5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step24139 : Forces 13 101 9 [1,2,0,0,6,0,0,0,5,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step24140 : Forces 13 101 9 [1,2,8,0,6,0,0,0,5,7,0,4] [] Required := by
  refine priced 10001 [(741,p 0x64c5a862d265544731468a41852082902),(370,p 0x64c5a862d25513c731468a41852082902),(1852,p 0x2d6b2279a318a)] ?_
  decide +kernel

theorem step24141 : Forces 13 101 9 [1,2,0,8,6,0,0,0,5,7,0,4] [] Required := by
  refine priced 9999 [(370,p 0x64c5a862d26554c831439882c518828c2),(741,p 0x64c5a862d25d544731439882c518828c2),(370,p 0x2d6b1e318c),(1112,p 0xb5ac318c)] ?_
  decide +kernel

theorem step54102 : Forces 13 101 10 [1,2,0,0,6,8,0,0,5,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step54103 : Forces 13 101 10 [1,2,9,0,6,8,0,0,5,7,0,4] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step54104 : Forces 13 101 10 [1,2,0,9,6,8,0,0,5,7,0,4] [] Required := by
  refine priced 33 [(2,p 0x3262d4316932a92730839439c834618830c2),(1,p 0x3262d4316932a92730839439c82c518828c2),(3,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step105035 : Forces 13 101 11 [1,2,0,0,6,8,9,0,5,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step105036 : Forces 13 101 11 [1,2,10,0,6,8,9,0,5,7,0,4] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step105037 : Forces 13 101 11 [1,2,0,10,6,8,9,0,5,7,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105038 : Forces 13 101 11 [1,2,0,0,6,8,9,10,5,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step105039 : Forces 13 101 11 [1,2,0,0,6,8,9,0,5,7,10,4] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step54105 : Forces 13 101 10 [1,2,0,0,6,8,9,0,5,7,0,4] [] Required := by
  refine splitGap ?_ step105035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105036⟩, step105037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105038⟩, True.intro⟩, True.intro⟩, step105039⟩, True.intro⟩
  decide +kernel

theorem step54106 : Forces 13 101 10 [1,2,0,0,6,8,0,9,5,7,0,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step54107 : Forces 13 101 10 [1,2,0,0,6,8,0,0,5,7,9,4] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step24142 : Forces 13 101 9 [1,2,0,0,6,8,0,0,5,7,0,4] [] Required := by
  refine splitGap ?_ step54102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54103⟩, step54104⟩, True.intro⟩, True.intro⟩, step54105⟩, step54106⟩, True.intro⟩, True.intro⟩, step54107⟩, True.intro⟩
  decide +kernel

theorem step54108 : Forces 13 101 10 [1,2,0,0,6,0,8,0,5,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step54109 : Forces 13 101 10 [1,2,9,0,6,0,8,0,5,7,0,4] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step54110 : Forces 13 101 10 [1,2,0,9,6,0,8,0,5,7,0,4] [] Required := by
  refine priced 9999 [(833,p 0x3262d431692e520e4c831439882c518828c2),(278,p 0x3262d431692a4a0e44731439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step105040 : Forces 13 101 11 [1,2,0,0,6,9,8,0,5,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step105041 : Forces 13 101 11 [1,2,10,0,6,9,8,0,5,7,0,4] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step105042 : Forces 13 101 11 [1,2,0,10,6,9,8,0,5,7,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105043 : Forces 13 101 11 [1,2,0,0,6,9,8,10,5,7,0,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step105044 : Forces 13 101 11 [1,2,0,0,6,9,8,0,5,7,10,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step54111 : Forces 13 101 10 [1,2,0,0,6,9,8,0,5,7,0,4] [] Required := by
  refine splitGap ?_ step105040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105041⟩, step105042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105043⟩, True.intro⟩, True.intro⟩, step105044⟩, True.intro⟩
  decide +kernel

theorem step54112 : Forces 13 101 10 [1,2,0,0,6,0,8,9,5,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step54113 : Forces 13 101 10 [1,2,0,0,6,0,8,0,5,7,9,4] [] Required := by
  refine priced 10000 [(1333,p 0x54941c78e628d24418820c2),(667,p 0x54941c78e628d1c318818c2)] ?_
  decide +kernel

theorem step24143 : Forces 13 101 9 [1,2,0,0,6,0,8,0,5,7,0,4] [] Required := by
  refine splitGap ?_ step54108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54109⟩, step54110⟩, True.intro⟩, step54111⟩, True.intro⟩, step54112⟩, True.intro⟩, True.intro⟩, step54113⟩, True.intro⟩
  decide +kernel

theorem step24144 : Forces 13 101 9 [1,2,0,0,6,0,0,8,5,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step24145 : Forces 13 101 9 [1,2,0,0,6,0,0,0,5,7,8,4] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step10955 : Forces 13 101 8 [1,2,0,0,6,0,0,0,5,7,0,4] [] Required := by
  refine splitGap ?_ step24139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24140⟩, step24141⟩, True.intro⟩, step24142⟩, step24143⟩, step24144⟩, True.intro⟩, True.intro⟩, step24145⟩, True.intro⟩
  decide +kernel

theorem step24146 : Forces 13 101 9 [1,2,0,0,6,0,0,0,5,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step24147 : Forces 13 101 9 [1,2,8,0,6,0,0,0,5,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step54114 : Forces 13 101 10 [1,2,0,8,6,0,0,0,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step54115 : Forces 13 101 10 [1,2,9,8,6,0,0,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105045 : Forces 13 101 11 [1,2,0,8,6,9,0,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step105046 : Forces 13 101 11 [1,2,10,8,6,9,0,0,5,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step258225 : Forces 13 101 13 [1,2,0,8,6,9,10,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258226 : Forces 13 101 13 [1,2,12,8,6,9,10,0,5,0,7,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step258227 : Forces 13 101 13 [1,2,0,8,6,9,10,12,5,0,7,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step258228 : Forces 13 101 13 [1,2,0,8,6,9,10,0,5,12,7,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step170637 : Forces 13 101 12 [1,2,0,8,6,9,10,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258227⟩, True.intro⟩, step258228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105047 : Forces 13 101 11 [1,2,0,8,6,9,10,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170637
  decide +kernel

theorem step105048 : Forces 13 101 11 [1,2,0,8,6,9,0,10,5,0,7,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step105049 : Forces 13 101 11 [1,2,0,8,6,9,0,0,5,10,7,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step54116 : Forces 13 101 10 [1,2,0,8,6,9,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step105045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105047⟩, step105048⟩, True.intro⟩, step105049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105050 : Forces 13 101 11 [1,2,0,8,6,0,9,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105051 : Forces 13 101 11 [1,2,10,8,6,0,9,0,5,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step258229 : Forces 13 101 13 [1,2,0,8,6,10,9,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258230 : Forces 13 101 13 [1,2,12,8,6,10,9,0,5,0,7,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step258231 : Forces 13 101 13 [1,2,0,8,6,10,9,12,5,0,7,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step258232 : Forces 13 101 13 [1,2,0,8,6,10,9,0,5,12,7,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step170638 : Forces 13 101 12 [1,2,0,8,6,10,9,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258231⟩, True.intro⟩, step258232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105052 : Forces 13 101 11 [1,2,0,8,6,10,9,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170638
  decide +kernel

theorem step105053 : Forces 13 101 11 [1,2,0,8,6,0,9,10,5,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step105054 : Forces 13 101 11 [1,2,0,8,6,0,9,0,5,10,7,4] [] Required := by
  refine priced 10001 [(556,p 0x32520e4c831439882c518828c2),(555,p 0x2e4a0e44731439882c518828c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step54117 : Forces 13 101 10 [1,2,0,8,6,0,9,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step105050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105051⟩, True.intro⟩, True.intro⟩, step105052⟩, True.intro⟩, step105053⟩, True.intro⟩, step105054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54118 : Forces 13 101 10 [1,2,0,8,6,0,0,9,5,0,7,4] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step54119 : Forces 13 101 10 [1,2,0,8,6,0,0,0,5,9,7,4] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step24148 : Forces 13 101 9 [1,2,0,8,6,0,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step54114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54115⟩, True.intro⟩, True.intro⟩, step54116⟩, step54117⟩, step54118⟩, True.intro⟩, step54119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54120 : Forces 13 101 10 [1,2,0,0,6,8,0,0,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step54121 : Forces 13 101 10 [1,2,9,0,6,8,0,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105055 : Forces 13 101 11 [1,2,0,9,6,8,0,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step105056 : Forces 13 101 11 [1,2,10,9,6,8,0,0,5,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step258233 : Forces 13 101 13 [1,2,0,9,6,8,10,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258234 : Forces 13 101 13 [1,2,12,9,6,8,10,0,5,0,7,4] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step258235 : Forces 13 101 13 [1,2,0,9,6,8,10,12,5,0,7,4] [] Required := by
  refine priced 10005 [(444,p 0x326292314818a38c518528a3c718838c2),(223,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step258236 : Forces 13 101 13 [1,2,0,9,6,8,10,0,5,12,7,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step170639 : Forces 13 101 12 [1,2,0,9,6,8,10,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258235⟩, True.intro⟩, step258236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105057 : Forces 13 101 11 [1,2,0,9,6,8,10,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170639
  decide +kernel

theorem step105058 : Forces 13 101 11 [1,2,0,9,6,8,0,10,5,0,7,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step105059 : Forces 13 101 11 [1,2,0,9,6,8,0,0,5,10,7,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step54122 : Forces 13 101 10 [1,2,0,9,6,8,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step105055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105057⟩, step105058⟩, True.intro⟩, step105059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105060 : Forces 13 101 11 [1,2,0,0,6,8,9,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step105061 : Forces 13 101 11 [1,2,10,0,6,8,9,0,5,0,7,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step258237 : Forces 13 101 13 [1,2,0,10,6,8,9,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258238 : Forces 13 101 13 [1,2,12,10,6,8,9,0,5,0,7,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step258239 : Forces 13 101 13 [1,2,0,10,6,8,9,12,5,0,7,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step258240 : Forces 13 101 13 [1,2,0,10,6,8,9,0,5,12,7,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step170640 : Forces 13 101 12 [1,2,0,10,6,8,9,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258239⟩, True.intro⟩, step258240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105062 : Forces 13 101 11 [1,2,0,10,6,8,9,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170640
  decide +kernel

theorem step105063 : Forces 13 101 11 [1,2,0,0,6,8,9,10,5,0,7,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step105064 : Forces 13 101 11 [1,2,0,0,6,8,9,0,5,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step54123 : Forces 13 101 10 [1,2,0,0,6,8,9,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step105060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105061⟩, step105062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105063⟩, True.intro⟩, step105064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54124 : Forces 13 101 10 [1,2,0,0,6,8,0,9,5,0,7,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step54125 : Forces 13 101 10 [1,2,0,0,6,8,0,0,5,9,7,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step24149 : Forces 13 101 9 [1,2,0,0,6,8,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step54120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54121⟩, step54122⟩, True.intro⟩, True.intro⟩, step54123⟩, step54124⟩, True.intro⟩, step54125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54126 : Forces 13 101 10 [1,2,0,0,6,0,8,0,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step54127 : Forces 13 101 10 [1,2,9,0,6,0,8,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105065 : Forces 13 101 11 [1,2,0,9,6,0,8,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105066 : Forces 13 101 11 [1,2,10,9,6,0,8,0,5,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step258241 : Forces 13 101 13 [1,2,0,9,6,10,8,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258242 : Forces 13 101 13 [1,2,12,9,6,10,8,0,5,0,7,4] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step258243 : Forces 13 101 13 [1,2,0,9,6,10,8,12,5,0,7,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step258244 : Forces 13 101 13 [1,2,0,9,6,10,8,0,5,12,7,4] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step170641 : Forces 13 101 12 [1,2,0,9,6,10,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258243⟩, True.intro⟩, step258244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105067 : Forces 13 101 11 [1,2,0,9,6,10,8,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170641
  decide +kernel

theorem step105068 : Forces 13 101 11 [1,2,0,9,6,0,8,10,5,0,7,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step105069 : Forces 13 101 11 [1,2,0,9,6,0,8,0,5,10,7,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step54128 : Forces 13 101 10 [1,2,0,9,6,0,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step105065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105066⟩, True.intro⟩, True.intro⟩, step105067⟩, True.intro⟩, step105068⟩, True.intro⟩, step105069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105070 : Forces 13 101 11 [1,2,0,0,6,9,8,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step404819 : Forces 13 101 15 [1,2,10,0,6,9,8,0,5,0,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404820 : Forces 13 101 15 [1,2,10,14,6,9,8,0,5,0,7,4] [] Required := by
  refine priced 20 [(2,p 0x64c524a928389418420a),(1,p 0x3262924c841c420c)] ?_
  decide +kernel

theorem step444619 : Forces 13 101 17 [1,2,10,0,6,9,8,14,5,0,7,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444620 : Forces 13 101 17 [1,2,10,16,6,9,8,14,5,0,7,4] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step444621 : Forces 13 101 17 [1,2,10,0,6,9,8,14,5,16,7,4] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step432611 : Forces 13 101 16 [1,2,10,0,6,9,8,14,5,0,7,4] [] Required := by
  refine splitGap ?_ step444619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404821 : Forces 13 101 15 [1,2,10,0,6,9,8,14,5,0,7,4] [] Required := by
  refine advance 4 6 ?_ step432611
  decide +kernel

theorem step444622 : Forces 13 101 17 [1,2,10,0,6,9,8,0,5,14,7,4] [16] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step444623 : Forces 13 101 17 [1,2,10,16,6,9,8,0,5,14,7,4] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step444624 : Forces 13 101 17 [1,2,10,0,6,9,8,16,5,14,7,4] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step432612 : Forces 13 101 16 [1,2,10,0,6,9,8,0,5,14,7,4] [] Required := by
  refine splitGap ?_ step444622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404822 : Forces 13 101 15 [1,2,10,0,6,9,8,0,5,14,7,4] [] Required := by
  refine advance 4 6 ?_ step432612
  decide +kernel

theorem step350932 : Forces 13 101 14 [1,2,10,0,6,9,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step404819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404821⟩, True.intro⟩, step404822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258245 : Forces 13 101 13 [1,2,10,0,6,9,8,0,5,0,7,4] [] Required := by
  refine advance 0 3 ?_ step350932
  decide +kernel

theorem step170642 : Forces 13 101 12 [1,2,10,0,6,9,8,0,5,0,7,4] [] Required := by
  refine advance 1 3 ?_ step258245
  decide +kernel

theorem step105071 : Forces 13 101 11 [1,2,10,0,6,9,8,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170642
  decide +kernel

theorem step258246 : Forces 13 101 13 [1,2,0,10,6,9,8,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258247 : Forces 13 101 13 [1,2,12,10,6,9,8,0,5,0,7,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step258248 : Forces 13 101 13 [1,2,0,10,6,9,8,12,5,0,7,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step258249 : Forces 13 101 13 [1,2,0,10,6,9,8,0,5,12,7,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step170643 : Forces 13 101 12 [1,2,0,10,6,9,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258248⟩, True.intro⟩, step258249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105072 : Forces 13 101 11 [1,2,0,10,6,9,8,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170643
  decide +kernel

theorem step105073 : Forces 13 101 11 [1,2,0,0,6,9,8,10,5,0,7,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step105074 : Forces 13 101 11 [1,2,0,0,6,9,8,0,5,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step54129 : Forces 13 101 10 [1,2,0,0,6,9,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step105070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105071⟩, step105072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105073⟩, True.intro⟩, step105074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54130 : Forces 13 101 10 [1,2,0,0,6,0,8,9,5,0,7,4] [] Required := by
  refine priced 9999 [(952,p 0x19314918a40a51c992628f2c518828c2),(477,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step105075 : Forces 13 101 11 [1,2,0,0,6,0,8,0,5,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step105076 : Forces 13 101 11 [1,2,10,0,6,0,8,0,5,9,7,4] [] Required := by
  refine priced 10001 [(1429,p 0x264a0e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step105077 : Forces 13 101 11 [1,2,0,10,6,0,8,0,5,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step105078 : Forces 13 101 11 [1,2,0,0,6,10,8,0,5,9,7,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step105079 : Forces 13 101 11 [1,2,0,0,6,0,8,10,5,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step54131 : Forces 13 101 10 [1,2,0,0,6,0,8,0,5,9,7,4] [] Required := by
  refine splitGap ?_ step105075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105076⟩, step105077⟩, True.intro⟩, step105078⟩, True.intro⟩, step105079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24150 : Forces 13 101 9 [1,2,0,0,6,0,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step54126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54127⟩, step54128⟩, True.intro⟩, step54129⟩, True.intro⟩, step54130⟩, True.intro⟩, step54131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24151 : Forces 13 101 9 [1,2,0,0,6,0,0,8,5,0,7,4] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d34518828c2)] ?_
  decide +kernel

theorem step24152 : Forces 13 101 9 [1,2,0,0,6,0,0,0,5,8,7,4] [] Required := by
  refine priced 10000 [(1333,p 0xaa678e628d24418820c2),(667,p 0xaa678e628d1c318818c2)] ?_
  decide +kernel

theorem step10956 : Forces 13 101 8 [1,2,0,0,6,0,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step24146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24147⟩, step24148⟩, True.intro⟩, step24149⟩, step24150⟩, step24151⟩, True.intro⟩, step24152⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
