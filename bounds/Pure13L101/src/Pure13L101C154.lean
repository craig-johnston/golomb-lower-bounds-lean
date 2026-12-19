import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10965 : Forces 13 101 8 [1,2,0,0,0,0,6,0,5,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step10966 : Forces 13 101 8 [1,2,7,0,0,0,6,0,5,0,0,4] [] Required := by
  refine priced 10001 [(667,p 0xcb2629254a41c9a268a41852082902),(666,p 0xcb25a924c941c79e58841842082102),(667,p 0xc94a5084207962108),(667,p 0x32529421081a294a)] ?_
  decide +kernel

theorem step10967 : Forces 13 101 8 [1,2,0,7,0,0,6,0,5,0,0,4] [] Required := by
  refine priced 16 [(1,p 0xcb262925ca41c99e39482c518828c2),(1,p 0xcb2629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step24188 : Forces 13 101 9 [1,2,0,0,7,0,6,0,5,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step54186 : Forces 13 101 10 [1,2,8,0,7,0,6,0,5,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step54187 : Forces 13 101 10 [1,2,8,9,7,0,6,0,5,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step54188 : Forces 13 101 10 [1,2,8,0,7,9,6,0,5,0,0,4] [] Required := by
  refine priced 9997 [(526,p 0x32c98a4992d0714830941478e41872083902),(527,p 0xcae52924c841c2108),(1052,p 0x32a94a4884202108)] ?_
  decide +kernel

theorem step54189 : Forces 13 101 10 [1,2,8,0,7,0,6,9,5,0,0,4] [] Required := by
  refine priced 10000 [(270,p 0x32c98a48c5205a8e54931478a41852082902),(271,p 0x32c98a48c520528e4c931468a41852082902),(270,p 0x32c98a48a520528e4c931468a41852082902),(270,p 0x1964c52452904c831468a41852082902)] ?_
  decide +kernel

theorem step54190 : Forces 13 101 10 [1,2,8,0,7,0,6,0,5,9,0,4] [] Required := by
  refine priced 10002 [(357,p 0x3262d431692a520e4c831468a41852082902),(357,p 0x3262d431692a520e44731468a41852082902),(715,p 0x3262d431692a4a0e44731458841842082102),(1428,p 0xb5ac318c)] ?_
  decide +kernel

theorem step258274 : Forces 13 101 13 [1,2,8,0,7,0,6,0,5,0,9,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step258275 : Forces 13 101 13 [1,2,8,12,7,0,6,0,5,0,9,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step404823 : Forces 13 101 15 [1,2,8,0,7,12,6,0,5,0,9,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404824 : Forces 13 101 15 [1,2,8,14,7,12,6,0,5,0,9,4] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step404825 : Forces 13 101 15 [1,2,8,0,7,12,6,14,5,0,9,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step404826 : Forces 13 101 15 [1,2,8,0,7,12,6,0,5,14,9,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step350933 : Forces 13 101 14 [1,2,8,0,7,12,6,0,5,0,9,4] [] Required := by
  refine splitGap ?_ step404823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404825⟩, True.intro⟩, step404826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258276 : Forces 13 101 13 [1,2,8,0,7,12,6,0,5,0,9,4] [] Required := by
  refine advance 10 12 ?_ step350933
  decide +kernel

theorem step258277 : Forces 13 101 13 [1,2,8,0,7,0,6,12,5,0,9,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48a520528e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step258278 : Forces 13 101 13 [1,2,8,0,7,0,6,0,5,12,9,4] [] Required := by
  refine priced 8 [(1,p 0x2a4a0e44731458a41852082902),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step170658 : Forces 13 101 12 [1,2,8,0,7,0,6,0,5,0,9,4] [] Required := by
  refine splitGap ?_ step258274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step258275⟩, True.intro⟩, step258276⟩, True.intro⟩, step258277⟩, True.intro⟩, step258278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105155 : Forces 13 101 11 [1,2,8,0,7,0,6,0,5,0,9,4] [] Required := by
  refine advance 0 3 ?_ step170658
  decide +kernel

theorem step54191 : Forces 13 101 10 [1,2,8,0,7,0,6,0,5,0,9,4] [] Required := by
  refine advance 1 3 ?_ step105155
  decide +kernel

theorem step24189 : Forces 13 101 9 [1,2,8,0,7,0,6,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step54186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54187⟩, True.intro⟩, step54188⟩, True.intro⟩, step54189⟩, True.intro⟩, step54190⟩, step54191⟩, True.intro⟩
  decide +kernel

theorem step24190 : Forces 13 101 9 [1,2,0,8,7,0,6,0,5,0,0,4] [] Required := by
  refine priced 9999 [(833,p 0x65931492e520e4c831439882c518828c2),(278,p 0x65931492a4a0e44731439882c518828c2),(556,p 0x5ca528318c)] ?_
  decide +kernel

theorem step54192 : Forces 13 101 10 [1,2,0,0,7,8,6,0,5,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step54193 : Forces 13 101 10 [1,2,9,0,7,8,6,0,5,0,0,4] [] Required := by
  refine priced 9997 [(526,p 0x32c98a4992d0714830941478e41872083902),(527,p 0xcae52924c841c2108),(1052,p 0x32a94a4884202108)] ?_
  decide +kernel

theorem step54194 : Forces 13 101 10 [1,2,0,9,7,8,6,0,5,0,0,4] [] Required := by
  refine priced 4998 [(128,p 0x32c98a499310716830a4144a083c718838c2),(513,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step54195 : Forces 13 101 10 [1,2,0,0,7,8,6,9,5,0,0,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step54196 : Forces 13 101 10 [1,2,0,0,7,8,6,0,5,9,0,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step105156 : Forces 13 101 11 [1,2,0,0,7,8,6,0,5,0,9,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step105157 : Forces 13 101 11 [1,2,10,0,7,8,6,0,5,0,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step105158 : Forces 13 101 11 [1,2,0,10,7,8,6,0,5,0,9,4] [] Required := by
  refine priced 9 [(1,p 0x64c524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105159 : Forces 13 101 11 [1,2,0,0,7,8,6,10,5,0,9,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step105160 : Forces 13 101 11 [1,2,0,0,7,8,6,0,5,10,9,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step54197 : Forces 13 101 10 [1,2,0,0,7,8,6,0,5,0,9,4] [] Required := by
  refine splitGap ?_ step105156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105157⟩, step105158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105159⟩, True.intro⟩, step105160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24191 : Forces 13 101 9 [1,2,0,0,7,8,6,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step54192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54193⟩, step54194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54195⟩, True.intro⟩, step54196⟩, step54197⟩, True.intro⟩
  decide +kernel

theorem step24192 : Forces 13 101 9 [1,2,0,0,7,0,6,8,5,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x659314916a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step54198 : Forces 13 101 10 [1,2,0,0,7,0,6,0,5,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step54199 : Forces 13 101 10 [1,2,9,0,7,0,6,0,5,8,0,4] [] Required := by
  refine priced 10002 [(357,p 0x3262d431692a520e4c831468a41852082902),(357,p 0x3262d431692a520e44731468a41852082902),(715,p 0x3262d431692a4a0e44731458841842082102),(1428,p 0xb5ac318c)] ?_
  decide +kernel

theorem step54200 : Forces 13 101 10 [1,2,0,9,7,0,6,0,5,8,0,4] [] Required := by
  refine priced 9999 [(833,p 0x3262d431692e520e4c831439882c518828c2),(278,p 0x3262d431692a4a0e44731439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step105161 : Forces 13 101 11 [1,2,0,0,7,9,6,0,5,8,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step105162 : Forces 13 101 11 [1,2,10,0,7,9,6,0,5,8,0,4] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step105163 : Forces 13 101 11 [1,2,0,10,7,9,6,0,5,8,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105164 : Forces 13 101 11 [1,2,0,0,7,9,6,10,5,8,0,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step105165 : Forces 13 101 11 [1,2,0,0,7,9,6,0,5,8,10,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step54201 : Forces 13 101 10 [1,2,0,0,7,9,6,0,5,8,0,4] [] Required := by
  refine splitGap ?_ step105161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105162⟩, step105163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105164⟩, True.intro⟩, True.intro⟩, step105165⟩, True.intro⟩
  decide +kernel

theorem step54202 : Forces 13 101 10 [1,2,0,0,7,0,6,9,5,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step54203 : Forces 13 101 10 [1,2,0,0,7,0,6,0,5,8,9,4] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step24193 : Forces 13 101 9 [1,2,0,0,7,0,6,0,5,8,0,4] [] Required := by
  refine splitGap ?_ step54198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54199⟩, step54200⟩, True.intro⟩, step54201⟩, True.intro⟩, step54202⟩, True.intro⟩, True.intro⟩, step54203⟩, True.intro⟩
  decide +kernel

theorem step54204 : Forces 13 101 10 [1,2,0,0,7,0,6,0,5,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step54205 : Forces 13 101 10 [1,2,9,0,7,0,6,0,5,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step105166 : Forces 13 101 11 [1,2,0,9,7,0,6,0,5,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105167 : Forces 13 101 11 [1,2,10,9,7,0,6,0,5,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105168 : Forces 13 101 11 [1,2,0,9,7,10,6,0,5,0,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step105169 : Forces 13 101 11 [1,2,0,9,7,0,6,10,5,0,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step170659 : Forces 13 101 12 [1,2,0,9,7,0,6,0,5,10,8,4] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step170660 : Forces 13 101 12 [1,2,11,9,7,0,6,0,5,10,8,4] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step170661 : Forces 13 101 12 [1,2,0,9,7,11,6,0,5,10,8,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step170662 : Forces 13 101 12 [1,2,0,9,7,0,6,11,5,10,8,4] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step105170 : Forces 13 101 11 [1,2,0,9,7,0,6,0,5,10,8,4] [] Required := by
  refine splitGap ?_ step170659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170660⟩, True.intro⟩, True.intro⟩, step170661⟩, True.intro⟩, step170662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54206 : Forces 13 101 10 [1,2,0,9,7,0,6,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step105166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105167⟩, True.intro⟩, True.intro⟩, step105168⟩, True.intro⟩, step105169⟩, True.intro⟩, step105170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105171 : Forces 13 101 11 [1,2,0,0,7,9,6,0,5,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step105172 : Forces 13 101 11 [1,2,10,0,7,9,6,0,5,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step170663 : Forces 13 101 12 [1,2,0,10,7,9,6,0,5,0,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step170664 : Forces 13 101 12 [1,2,11,10,7,9,6,0,5,0,8,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step170665 : Forces 13 101 12 [1,2,0,10,7,9,6,11,5,0,8,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step170666 : Forces 13 101 12 [1,2,0,10,7,9,6,0,5,11,8,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step105173 : Forces 13 101 11 [1,2,0,10,7,9,6,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step170663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170665⟩, True.intro⟩, step170666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105174 : Forces 13 101 11 [1,2,0,0,7,9,6,10,5,0,8,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step105175 : Forces 13 101 11 [1,2,0,0,7,9,6,0,5,10,8,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step54207 : Forces 13 101 10 [1,2,0,0,7,9,6,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step105171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105172⟩, step105173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105174⟩, True.intro⟩, step105175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54208 : Forces 13 101 10 [1,2,0,0,7,0,6,9,5,0,8,4] [] Required := by
  refine priced 9999 [(714,p 0x19314918a40b51c992628f2c518828c2),(238,p 0x19314916a40a51c992628f2c518828c2),(477,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step105176 : Forces 13 101 11 [1,2,0,0,7,0,6,0,5,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step105177 : Forces 13 101 11 [1,2,10,0,7,0,6,0,5,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105178 : Forces 13 101 11 [1,2,0,10,7,0,6,0,5,9,8,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step105179 : Forces 13 101 11 [1,2,0,0,7,10,6,0,5,9,8,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step105180 : Forces 13 101 11 [1,2,0,0,7,0,6,10,5,9,8,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step54209 : Forces 13 101 10 [1,2,0,0,7,0,6,0,5,9,8,4] [] Required := by
  refine splitGap ?_ step105176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105177⟩, step105178⟩, True.intro⟩, step105179⟩, True.intro⟩, step105180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24194 : Forces 13 101 9 [1,2,0,0,7,0,6,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step54204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54205⟩, step54206⟩, True.intro⟩, step54207⟩, True.intro⟩, step54208⟩, True.intro⟩, step54209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10968 : Forces 13 101 8 [1,2,0,0,7,0,6,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step24188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24189⟩, step24190⟩, True.intro⟩, step24191⟩, True.intro⟩, step24192⟩, True.intro⟩, step24193⟩, step24194⟩, True.intro⟩
  decide +kernel

theorem step24195 : Forces 13 101 9 [1,2,0,0,0,7,6,0,5,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step24196 : Forces 13 101 9 [1,2,8,0,0,7,6,0,5,0,0,4] [] Required := by
  refine priced 9998 [(208,p 0x65931492e520e25062678c41862083102),(1250,p 0x6592d49264a0e21061e58841842082102),(209,p 0x32a94a49321071a2108),(625,p 0xcaa529221081a2108),(208,p 0x32529421081a2108)] ?_
  decide +kernel

theorem step24197 : Forces 13 101 9 [1,2,0,8,0,7,6,0,5,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step54210 : Forces 13 101 10 [1,2,0,0,8,7,6,0,5,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step54211 : Forces 13 101 10 [1,2,9,0,8,7,6,0,5,0,0,4] [] Required := by
  refine priced 9997 [(526,p 0x32c98a4992d0714830941478e41872083902),(527,p 0xcae52924c841c2108),(1052,p 0x32a94a4884202108)] ?_
  decide +kernel

theorem step54212 : Forces 13 101 10 [1,2,0,9,8,7,6,0,5,0,0,4] [] Required := by
  refine priced 4998 [(128,p 0x32c98a499310716830a4144a083c718838c2),(513,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step54213 : Forces 13 101 10 [1,2,0,0,8,7,6,9,5,0,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step105181 : Forces 13 101 11 [1,2,0,0,8,7,6,0,5,9,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step105182 : Forces 13 101 11 [1,2,10,0,8,7,6,0,5,9,0,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step105183 : Forces 13 101 11 [1,2,0,10,8,7,6,0,5,9,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105184 : Forces 13 101 11 [1,2,0,0,8,7,6,10,5,9,0,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step105185 : Forces 13 101 11 [1,2,0,0,8,7,6,0,5,9,10,4] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step54214 : Forces 13 101 10 [1,2,0,0,8,7,6,0,5,9,0,4] [] Required := by
  refine splitGap ?_ step105181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105182⟩, step105183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105184⟩, True.intro⟩, True.intro⟩, step105185⟩, True.intro⟩
  decide +kernel

theorem step54215 : Forces 13 101 10 [1,2,0,0,8,7,6,0,5,0,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step24198 : Forces 13 101 9 [1,2,0,0,8,7,6,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step54210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54211⟩, step54212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54213⟩, True.intro⟩, step54214⟩, step54215⟩, True.intro⟩
  decide +kernel

theorem step24199 : Forces 13 101 9 [1,2,0,0,0,7,6,8,5,0,0,4] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step24200 : Forces 13 101 9 [1,2,0,0,0,7,6,0,5,8,0,4] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step54216 : Forces 13 101 10 [1,2,0,0,0,7,6,0,5,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step54217 : Forces 13 101 10 [1,2,9,0,0,7,6,0,5,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step54218 : Forces 13 101 10 [1,2,0,9,0,7,6,0,5,0,8,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step105186 : Forces 13 101 11 [1,2,0,0,9,7,6,0,5,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step105187 : Forces 13 101 11 [1,2,10,0,9,7,6,0,5,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step170667 : Forces 13 101 12 [1,2,0,10,9,7,6,0,5,0,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step170668 : Forces 13 101 12 [1,2,11,10,9,7,6,0,5,0,8,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step170669 : Forces 13 101 12 [1,2,0,10,9,7,6,11,5,0,8,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step170670 : Forces 13 101 12 [1,2,0,10,9,7,6,0,5,11,8,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step105188 : Forces 13 101 11 [1,2,0,10,9,7,6,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step170667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170669⟩, True.intro⟩, step170670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105189 : Forces 13 101 11 [1,2,0,0,9,7,6,10,5,0,8,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step105190 : Forces 13 101 11 [1,2,0,0,9,7,6,0,5,10,8,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step54219 : Forces 13 101 10 [1,2,0,0,9,7,6,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step105186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105187⟩, step105188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105189⟩, True.intro⟩, step105190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54220 : Forces 13 101 10 [1,2,0,0,0,7,6,9,5,0,8,4] [] Required := by
  refine priced 9997 [(256,p 0x19314918a40b51c528c4d134618830c2),(513,p 0x64c524529044d24418820c2),(513,p 0x64b52452903cd24418820c2),(256,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step54221 : Forces 13 101 10 [1,2,0,0,0,7,6,0,5,9,8,4] [] Required := by
  refine priced 10000 [(1333,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cb1c318818c2),(667,p 0x162108)] ?_
  decide +kernel

theorem step24201 : Forces 13 101 9 [1,2,0,0,0,7,6,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step54216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54217⟩, step54218⟩, step54219⟩, True.intro⟩, True.intro⟩, step54220⟩, True.intro⟩, step54221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10969 : Forces 13 101 8 [1,2,0,0,0,7,6,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step24195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24196⟩, step24197⟩, step24198⟩, True.intro⟩, True.intro⟩, step24199⟩, True.intro⟩, step24200⟩, step24201⟩, True.intro⟩
  decide +kernel

theorem step10970 : Forces 13 101 8 [1,2,0,0,0,0,6,7,5,0,0,4] [] Required := by
  refine priced 10003 [(247,p 0xcb26292314818a3954d134618830c2),(494,p 0xcb26292314816a3954cf2c518828c2),(864,p 0xc94a50d2c91c318818c2)] ?_
  decide +kernel

theorem step10971 : Forces 13 101 8 [1,2,0,0,0,0,6,0,5,7,0,4] [] Required := by
  refine priced 6 [(1,p 0xc98b50c5a4a9283913cd24418820c2)] ?_
  decide +kernel

theorem step24202 : Forces 13 101 9 [1,2,0,0,0,0,6,0,5,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step24203 : Forces 13 101 9 [1,2,8,0,0,0,6,0,5,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step54222 : Forces 13 101 10 [1,2,0,8,0,0,6,0,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step54223 : Forces 13 101 10 [1,2,9,8,0,0,6,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105191 : Forces 13 101 11 [1,2,0,8,9,0,6,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105192 : Forces 13 101 11 [1,2,10,8,9,0,6,0,5,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step258279 : Forces 13 101 13 [1,2,0,8,9,10,6,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258280 : Forces 13 101 13 [1,2,12,8,9,10,6,0,5,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step258281 : Forces 13 101 13 [1,2,0,8,9,10,6,12,5,0,7,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step258282 : Forces 13 101 13 [1,2,0,8,9,10,6,0,5,12,7,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step170671 : Forces 13 101 12 [1,2,0,8,9,10,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258281⟩, True.intro⟩, step258282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105193 : Forces 13 101 11 [1,2,0,8,9,10,6,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170671
  decide +kernel

theorem step105194 : Forces 13 101 11 [1,2,0,8,9,0,6,10,5,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step105195 : Forces 13 101 11 [1,2,0,8,9,0,6,0,5,10,7,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step54224 : Forces 13 101 10 [1,2,0,8,9,0,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step105191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105192⟩, True.intro⟩, True.intro⟩, step105193⟩, True.intro⟩, step105194⟩, True.intro⟩, step105195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105196 : Forces 13 101 11 [1,2,0,8,0,9,6,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step105197 : Forces 13 101 11 [1,2,10,8,0,9,6,0,5,0,7,4] [] Required := by
  refine priced 25 [(1,p 0xc98a495250712830f1ca40c51852882942),(3,p 0x193149264a0e21061e3148),(3,p 0x4210)] ?_
  decide +kernel

theorem step258283 : Forces 13 101 13 [1,2,0,8,10,9,6,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258284 : Forces 13 101 13 [1,2,12,8,10,9,6,0,5,0,7,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step258285 : Forces 13 101 13 [1,2,0,8,10,9,6,12,5,0,7,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step258286 : Forces 13 101 13 [1,2,0,8,10,9,6,0,5,12,7,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step170672 : Forces 13 101 12 [1,2,0,8,10,9,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258285⟩, True.intro⟩, step258286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105198 : Forces 13 101 11 [1,2,0,8,10,9,6,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170672
  decide +kernel

theorem step105199 : Forces 13 101 11 [1,2,0,8,0,9,6,10,5,0,7,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step105200 : Forces 13 101 11 [1,2,0,8,0,9,6,0,5,10,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step54225 : Forces 13 101 10 [1,2,0,8,0,9,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step105196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105197⟩, True.intro⟩, step105198⟩, True.intro⟩, True.intro⟩, step105199⟩, True.intro⟩, step105200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54226 : Forces 13 101 10 [1,2,0,8,0,0,6,9,5,0,7,4] [] Required := by
  refine priced 10002 [(79,p 0x19314918a40b51c9a239482c518828c2),(715,p 0x19314916a40a51c9a239482c518828c2),(317,p 0xc98a48a52099e314824418820c2),(159,p 0x5ca52489a294824418820c2)] ?_
  decide +kernel

theorem step54227 : Forces 13 101 10 [1,2,0,8,0,0,6,0,5,9,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c89e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step24204 : Forces 13 101 9 [1,2,0,8,0,0,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step54222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54223⟩, True.intro⟩, step54224⟩, step54225⟩, True.intro⟩, step54226⟩, True.intro⟩, step54227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54228 : Forces 13 101 10 [1,2,0,0,8,0,6,0,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step54229 : Forces 13 101 10 [1,2,9,0,8,0,6,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105201 : Forces 13 101 11 [1,2,0,9,8,0,6,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105202 : Forces 13 101 11 [1,2,10,9,8,0,6,0,5,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step258287 : Forces 13 101 13 [1,2,0,9,8,10,6,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258288 : Forces 13 101 13 [1,2,12,9,8,10,6,0,5,0,7,4] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step258289 : Forces 13 101 13 [1,2,0,9,8,10,6,12,5,0,7,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step258290 : Forces 13 101 13 [1,2,0,9,8,10,6,0,5,12,7,4] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step170673 : Forces 13 101 12 [1,2,0,9,8,10,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258289⟩, True.intro⟩, step258290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105203 : Forces 13 101 11 [1,2,0,9,8,10,6,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170673
  decide +kernel

theorem step105204 : Forces 13 101 11 [1,2,0,9,8,0,6,10,5,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step105205 : Forces 13 101 11 [1,2,0,9,8,0,6,0,5,10,7,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step54230 : Forces 13 101 10 [1,2,0,9,8,0,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step105201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105202⟩, True.intro⟩, True.intro⟩, step105203⟩, True.intro⟩, step105204⟩, True.intro⟩, step105205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105206 : Forces 13 101 11 [1,2,0,0,8,9,6,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step404827 : Forces 13 101 15 [1,2,10,0,8,9,6,0,5,0,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404828 : Forces 13 101 15 [1,2,10,14,8,9,6,0,5,0,7,4] [] Required := by
  refine priced 13 [(1,p 0x64c524a928389418420a),(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step444625 : Forces 13 101 17 [1,2,10,0,8,9,6,14,5,0,7,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444626 : Forces 13 101 17 [1,2,10,16,8,9,6,14,5,0,7,4] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step444627 : Forces 13 101 17 [1,2,10,0,8,9,6,14,5,16,7,4] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step432613 : Forces 13 101 16 [1,2,10,0,8,9,6,14,5,0,7,4] [] Required := by
  refine splitGap ?_ step444625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404829 : Forces 13 101 15 [1,2,10,0,8,9,6,14,5,0,7,4] [] Required := by
  refine advance 5 7 ?_ step432613
  decide +kernel

theorem step444628 : Forces 13 101 17 [1,2,10,0,8,9,6,0,5,14,7,4] [16] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step444629 : Forces 13 101 17 [1,2,10,16,8,9,6,0,5,14,7,4] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step444630 : Forces 13 101 17 [1,2,10,0,8,9,6,16,5,14,7,4] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step432614 : Forces 13 101 16 [1,2,10,0,8,9,6,0,5,14,7,4] [] Required := by
  refine splitGap ?_ step444628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404830 : Forces 13 101 15 [1,2,10,0,8,9,6,0,5,14,7,4] [] Required := by
  refine advance 5 7 ?_ step432614
  decide +kernel

theorem step350934 : Forces 13 101 14 [1,2,10,0,8,9,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step404827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404828⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404829⟩, True.intro⟩, step404830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258291 : Forces 13 101 13 [1,2,10,0,8,9,6,0,5,0,7,4] [] Required := by
  refine advance 0 3 ?_ step350934
  decide +kernel

theorem step170674 : Forces 13 101 12 [1,2,10,0,8,9,6,0,5,0,7,4] [] Required := by
  refine advance 1 3 ?_ step258291
  decide +kernel

theorem step105207 : Forces 13 101 11 [1,2,10,0,8,9,6,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170674
  decide +kernel

theorem step258292 : Forces 13 101 13 [1,2,0,10,8,9,6,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258293 : Forces 13 101 13 [1,2,12,10,8,9,6,0,5,0,7,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step258294 : Forces 13 101 13 [1,2,0,10,8,9,6,12,5,0,7,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step258295 : Forces 13 101 13 [1,2,0,10,8,9,6,0,5,12,7,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step170675 : Forces 13 101 12 [1,2,0,10,8,9,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258294⟩, True.intro⟩, step258295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105208 : Forces 13 101 11 [1,2,0,10,8,9,6,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170675
  decide +kernel

theorem step105209 : Forces 13 101 11 [1,2,0,0,8,9,6,10,5,0,7,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step105210 : Forces 13 101 11 [1,2,0,0,8,9,6,0,5,10,7,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step54231 : Forces 13 101 10 [1,2,0,0,8,9,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step105206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105207⟩, step105208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105209⟩, True.intro⟩, step105210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54232 : Forces 13 101 10 [1,2,0,0,8,0,6,9,5,0,7,4] [] Required := by
  refine priced 9999 [(714,p 0x19314918a40b51c992628f2c518828c2),(238,p 0x19314916a40a51c992628f2c518828c2),(477,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step105211 : Forces 13 101 11 [1,2,0,0,8,0,6,0,5,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step105212 : Forces 13 101 11 [1,2,10,0,8,0,6,0,5,9,7,4] [] Required := by
  refine priced 10001 [(1429,p 0x264a0e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step258296 : Forces 13 101 13 [1,2,0,10,8,0,6,0,5,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step258297 : Forces 13 101 13 [1,2,12,10,8,0,6,0,5,9,7,4] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step258298 : Forces 13 101 13 [1,2,0,10,8,12,6,0,5,9,7,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step258299 : Forces 13 101 13 [1,2,0,10,8,0,6,12,5,9,7,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step170676 : Forces 13 101 12 [1,2,0,10,8,0,6,0,5,9,7,4] [] Required := by
  refine splitGap ?_ step258296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258297⟩, True.intro⟩, True.intro⟩, step258298⟩, True.intro⟩, step258299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105213 : Forces 13 101 11 [1,2,0,10,8,0,6,0,5,9,7,4] [] Required := by
  refine advance 10 12 ?_ step170676
  decide +kernel

theorem step105214 : Forces 13 101 11 [1,2,0,0,8,10,6,0,5,9,7,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step105215 : Forces 13 101 11 [1,2,0,0,8,0,6,10,5,9,7,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step54233 : Forces 13 101 10 [1,2,0,0,8,0,6,0,5,9,7,4] [] Required := by
  refine splitGap ?_ step105211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105212⟩, step105213⟩, True.intro⟩, step105214⟩, True.intro⟩, step105215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24205 : Forces 13 101 9 [1,2,0,0,8,0,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step54228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54229⟩, step54230⟩, True.intro⟩, step54231⟩, True.intro⟩, step54232⟩, True.intro⟩, step54233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54234 : Forces 13 101 10 [1,2,0,0,0,8,6,0,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step54235 : Forces 13 101 10 [1,2,9,0,0,8,6,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105216 : Forces 13 101 11 [1,2,0,9,0,8,6,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step105217 : Forces 13 101 11 [1,2,10,9,0,8,6,0,5,0,7,4] [] Required := by
  refine priced 25 [(1,p 0xc98a495250712830f1ca40c51852882942),(3,p 0x193149264a0e21061e3148),(3,p 0x4210)] ?_
  decide +kernel

theorem step258300 : Forces 13 101 13 [1,2,0,9,10,8,6,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258301 : Forces 13 101 13 [1,2,12,9,10,8,6,0,5,0,7,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step258302 : Forces 13 101 13 [1,2,0,9,10,8,6,12,5,0,7,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step258303 : Forces 13 101 13 [1,2,0,9,10,8,6,0,5,12,7,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step170677 : Forces 13 101 12 [1,2,0,9,10,8,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258302⟩, True.intro⟩, step258303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105218 : Forces 13 101 11 [1,2,0,9,10,8,6,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170677
  decide +kernel

theorem step105219 : Forces 13 101 11 [1,2,0,9,0,8,6,10,5,0,7,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step105220 : Forces 13 101 11 [1,2,0,9,0,8,6,0,5,10,7,4] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step54236 : Forces 13 101 10 [1,2,0,9,0,8,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step105216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105217⟩, True.intro⟩, step105218⟩, True.intro⟩, True.intro⟩, step105219⟩, True.intro⟩, step105220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105221 : Forces 13 101 11 [1,2,0,0,9,8,6,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step105222 : Forces 13 101 11 [1,2,10,0,9,8,6,0,5,0,7,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step258304 : Forces 13 101 13 [1,2,0,10,9,8,6,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258305 : Forces 13 101 13 [1,2,12,10,9,8,6,0,5,0,7,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step258306 : Forces 13 101 13 [1,2,0,10,9,8,6,12,5,0,7,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step258307 : Forces 13 101 13 [1,2,0,10,9,8,6,0,5,12,7,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step170678 : Forces 13 101 12 [1,2,0,10,9,8,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258306⟩, True.intro⟩, step258307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105223 : Forces 13 101 11 [1,2,0,10,9,8,6,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170678
  decide +kernel

theorem step105224 : Forces 13 101 11 [1,2,0,0,9,8,6,10,5,0,7,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step105225 : Forces 13 101 11 [1,2,0,0,9,8,6,0,5,10,7,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step54237 : Forces 13 101 10 [1,2,0,0,9,8,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step105221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105222⟩, step105223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105224⟩, True.intro⟩, step105225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54238 : Forces 13 101 10 [1,2,0,0,0,8,6,9,5,0,7,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step54239 : Forces 13 101 10 [1,2,0,0,0,8,6,0,5,9,7,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step24206 : Forces 13 101 9 [1,2,0,0,0,8,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step54234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54235⟩, step54236⟩, step54237⟩, True.intro⟩, True.intro⟩, step54238⟩, True.intro⟩, step54239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24207 : Forces 13 101 9 [1,2,0,0,0,0,6,8,5,0,7,4] [] Required := by
  refine priced 9999 [(833,p 0x326292314816a3934cf2c518828c2),(834,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step24208 : Forces 13 101 9 [1,2,0,0,0,0,6,0,5,8,7,4] [] Required := by
  refine priced 6 [(1,p 0xa9283913cd24418820c2)] ?_
  decide +kernel

theorem step10972 : Forces 13 101 8 [1,2,0,0,0,0,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step24202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24203⟩, step24204⟩, step24205⟩, step24206⟩, True.intro⟩, step24207⟩, True.intro⟩, step24208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4343 : Forces 13 101 7 [1,2,0,0,0,0,6,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step10965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10966⟩, step10967⟩, step10968⟩, step10969⟩, True.intro⟩, step10970⟩, True.intro⟩, step10971⟩, step10972⟩, True.intro⟩
  decide +kernel

end Pure13L101
