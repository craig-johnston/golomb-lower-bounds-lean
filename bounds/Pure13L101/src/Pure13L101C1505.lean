import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18677 : Forces 13 101 8 [1,0,0,0,4,0,0,5,0,3,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step18678 : Forces 13 101 8 [1,7,0,0,4,0,0,5,0,3,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step146849 : Forces 13 101 11 [1,0,7,0,4,0,0,5,0,3,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step146850 : Forces 13 101 11 [1,10,7,0,4,0,0,5,0,3,6,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step146851 : Forces 13 101 11 [1,0,7,10,4,0,0,5,0,3,6,2] [] Required := by
  refine priced 10000 [(48,p 0xc989417549314418820c31a3082),(104,p 0xc98941754931439881cc31a3082),(48,p 0xc98941754831439881cc31a3082),(19,p 0xc98941744831439881cc3162882),(200,p 0xc989417448314318818c3162882),(200,p 0xc989415448314318818c3162882),(19,p 0xc969415448314318818c3162882),(19,p 0x64b4a08a2398a18c4162882),(57,p 0x325a504511cc5122082),(38,p 0x3252504511cc5122082),(19,p 0x2a525045118c5122082),(915,p 0x525244f18c50e1882)] ?_
  decide +kernel

theorem step146852 : Forces 13 101 11 [1,0,7,0,4,10,0,5,0,3,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98941520e610728d1883162882),(1,p 0x1ce70a1082),(1,p 0x39ce)] ?_
  decide +kernel

theorem step318402 : Forces 13 101 13 [1,0,7,0,4,0,10,5,0,3,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step318403 : Forces 13 101 13 [1,12,7,0,4,0,10,5,0,3,6,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e44831468c41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step318404 : Forces 13 101 13 [1,0,7,12,4,0,10,5,0,3,6,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0624e44831439881cc3162882),(1667,p 0x18c60a1082)] ?_
  decide +kernel

theorem step387430 : Forces 13 101 14 [1,0,7,0,4,12,10,5,0,3,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step450268 : Forces 13 101 18 [1,13,7,0,4,12,10,5,0,3,6,2] [17] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step450269 : Forces 13 101 18 [1,13,7,17,4,12,10,5,0,3,6,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step450270 : Forces 13 101 18 [1,13,7,0,4,12,10,5,17,3,6,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step448249 : Forces 13 101 17 [1,13,7,0,4,12,10,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step450268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441275 : Forces 13 101 16 [1,13,7,0,4,12,10,5,0,3,6,2] [] Required := by
  refine advance 4 6 ?_ step448249
  decide +kernel

theorem step424163 : Forces 13 101 15 [1,13,7,0,4,12,10,5,0,3,6,2] [] Required := by
  refine advance 6 8 ?_ step441275
  decide +kernel

theorem step387431 : Forces 13 101 14 [1,13,7,0,4,12,10,5,0,3,6,2] [] Required := by
  refine advance 0 2 ?_ step424163
  decide +kernel

theorem step387432 : Forces 13 101 14 [1,0,7,13,4,12,10,5,0,3,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262502527122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step387433 : Forces 13 101 14 [1,0,7,0,4,12,10,5,13,3,6,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step318405 : Forces 13 101 13 [1,0,7,0,4,12,10,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step387430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387431⟩, True.intro⟩, step387432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318406 : Forces 13 101 13 [1,0,7,0,4,0,10,5,12,3,6,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step225151 : Forces 13 101 12 [1,0,7,0,4,0,10,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step318402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318403⟩, True.intro⟩, step318404⟩, True.intro⟩, step318405⟩, True.intro⟩, True.intro⟩, step318406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146853 : Forces 13 101 11 [1,0,7,0,4,0,10,5,0,3,6,2] [] Required := by
  refine advance 9 12 ?_ step225151
  decide +kernel

theorem step146854 : Forces 13 101 11 [1,0,7,0,4,0,0,5,10,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step85574 : Forces 13 101 10 [1,0,7,0,4,0,0,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step146849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step146850⟩, True.intro⟩, step146851⟩, True.intro⟩, step146852⟩, step146853⟩, True.intro⟩, step146854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41325 : Forces 13 101 9 [1,0,7,0,4,0,0,5,0,3,6,2] [] Required := by
  refine advance 9 11 ?_ step85574
  decide +kernel

theorem step18679 : Forces 13 101 8 [1,0,7,0,4,0,0,5,0,3,6,2] [] Required := by
  refine advance 10 12 ?_ step41325
  decide +kernel

theorem step18680 : Forces 13 101 8 [1,0,0,7,4,0,0,5,0,3,6,2] [] Required := by
  refine collision 3 5 9 12 11 ?_
  decide +kernel

theorem step18681 : Forces 13 101 8 [1,0,0,0,4,7,0,5,0,3,6,2] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step18682 : Forces 13 101 8 [1,0,0,0,4,0,7,5,0,3,6,2] [] Required := by
  refine priced 10002 [(575,p 0x19312818939320c5226962882),(201,p 0x19312818939120c51658e1882),(57,p 0x1494911cc51638e1882),(2184,p 0x18c61238a1082)] ?_
  decide +kernel

theorem step18683 : Forces 13 101 8 [1,0,0,0,4,0,0,5,7,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x4d320c51e5962882),(1,p 0x4d11cc51a4922082),(1,p 0x44f18c51638e1882)] ?_
  decide +kernel

theorem step8601 : Forces 13 101 7 [1,0,0,0,4,0,0,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step18677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18678⟩, step18679⟩, step18680⟩, True.intro⟩, step18681⟩, step18682⟩, True.intro⟩, step18683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3270 : Forces 13 101 6 [1,0,0,0,4,0,0,0,5,3,0,2] [] Required := by
  refine priced 10006 [(53,p 0x19316a18b49965528c51e79e3882),(158,p 0x19316a18b49955528c51e69a3082),(105,p 0x19316a18b49554f1cc51a5962882),(1105,p 0x19316a18b4954cf1cc51a58e1882),(158,p 0x19316a18b4954cf1cc51658e1882),(53,p 0x739c38a1082)] ?_
  decide +kernel

theorem step8602 : Forces 13 101 7 [1,0,0,0,4,0,0,0,0,3,5,2] [6] Required := by
  refine priced 18 [(1,p 0x6594d320c51e5962882),(1,p 0x6534d11cc51a4922082),(1,p 0x4d344f18c51638e1882)] ?_
  decide +kernel

theorem step8603 : Forces 13 101 7 [1,6,0,0,4,0,0,0,0,3,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step8604 : Forces 13 101 7 [1,0,6,0,4,0,0,0,0,3,5,2] [] Required := by
  refine priced 10001 [(278,p 0x32caa890628f1883162882),(1111,p 0x329a278e628b14830e1882),(833,p 0x2a8a278c628b10830e1882),(556,p 0x89e318c),(1666,p 0x4210)] ?_
  decide +kernel

theorem step8605 : Forces 13 101 7 [1,0,0,6,4,0,0,0,0,3,5,2] [] Required := by
  refine collision 3 5 9 12 10 ?_
  decide +kernel

theorem step8606 : Forces 13 101 7 [1,0,0,0,4,6,0,0,0,3,5,2] [] Required := by
  refine collision 4 6 9 12 10 ?_
  decide +kernel

theorem step85575 : Forces 13 101 10 [1,0,0,0,4,0,6,0,0,3,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step85576 : Forces 13 101 10 [1,9,0,0,4,0,6,0,0,3,5,2] [] Required := by
  refine collision 0 2 9 12 10 ?_
  decide +kernel

theorem step225152 : Forces 13 101 12 [1,0,9,0,4,0,6,0,0,3,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step225153 : Forces 13 101 12 [1,11,9,0,4,0,6,0,0,3,5,2] [] Required := by
  refine priced 5 [(1,p 0x32990838f1cc5162906),(1,p 0x1084063182108),(1,p 0x4210)] ?_
  decide +kernel

theorem step225154 : Forces 13 101 12 [1,0,9,11,4,0,6,0,0,3,5,2] [] Required := by
  refine priced 4 [(1,p 0x32890838f1cc50e1882)] ?_
  decide +kernel

theorem step225155 : Forces 13 101 12 [1,0,9,0,4,11,6,0,0,3,5,2] [] Required := by
  refine priced 10001 [(833,p 0xcaa420e210610828d14830e1882),(834,p 0x32890838d14830e1882),(833,p 0xaa2420e14840e1882)] ?_
  decide +kernel

theorem step318407 : Forces 13 101 13 [1,0,9,0,4,0,6,11,0,3,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step424164 : Forces 13 101 15 [1,12,9,0,4,0,6,11,0,3,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step441276 : Forces 13 101 16 [1,12,9,14,4,0,6,11,0,3,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step441277 : Forces 13 101 16 [1,12,9,14,4,15,6,11,0,3,5,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step441278 : Forces 13 101 16 [1,12,9,14,4,0,6,11,15,3,5,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step424165 : Forces 13 101 15 [1,12,9,14,4,0,6,11,0,3,5,2] [] Required := by
  refine splitGap ?_ step441276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441277⟩, True.intro⟩, True.intro⟩, step441278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424166 : Forces 13 101 15 [1,12,9,0,4,14,6,11,0,3,5,2] [] Required := by
  refine priced 3 [(1,p 0x2d29162106)] ?_
  decide +kernel

theorem step424167 : Forces 13 101 15 [1,12,9,0,4,0,6,11,14,3,5,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step387434 : Forces 13 101 14 [1,12,9,0,4,0,6,11,0,3,5,2] [] Required := by
  refine splitGap ?_ step424164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424165⟩, True.intro⟩, step424166⟩, True.intro⟩, True.intro⟩, step424167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318408 : Forces 13 101 13 [1,12,9,0,4,0,6,11,0,3,5,2] [] Required := by
  refine advance 0 2 ?_ step387434
  decide +kernel

theorem step318409 : Forces 13 101 13 [1,0,9,12,4,0,6,11,0,3,5,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0624e44831439881cc3162882),(1667,p 0x18c60a1082)] ?_
  decide +kernel

theorem step318410 : Forces 13 101 13 [1,0,9,0,4,12,6,11,0,3,5,2] [] Required := by
  refine priced 40 [(1,p 0x19312814938d14830e1882),(4,p 0xc92940d14830e1882),(5,p 0x14948b10830e1882)] ?_
  decide +kernel

theorem step318411 : Forces 13 101 13 [1,0,9,0,4,0,6,11,12,3,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step225156 : Forces 13 101 12 [1,0,9,0,4,0,6,11,0,3,5,2] [] Required := by
  refine splitGap ?_ step318407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318408⟩, True.intro⟩, step318409⟩, True.intro⟩, step318410⟩, True.intro⟩, True.intro⟩, step318411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225157 : Forces 13 101 12 [1,0,9,0,4,0,6,0,11,3,5,2] [] Required := by
  refine priced 8 [(1,p 0x54841c78e628d14830e1882),(1,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step146855 : Forces 13 101 11 [1,0,9,0,4,0,6,0,0,3,5,2] [] Required := by
  refine splitGap ?_ step225152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225153⟩, True.intro⟩, step225154⟩, True.intro⟩, step225155⟩, True.intro⟩, step225156⟩, step225157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85577 : Forces 13 101 10 [1,0,9,0,4,0,6,0,0,3,5,2] [] Required := by
  refine advance 9 12 ?_ step146855
  decide +kernel

theorem step85578 : Forces 13 101 10 [1,0,0,9,4,0,6,0,0,3,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1964a41c89062873106962882),(834,p 0x2a42103c631438a1082),(833,p 0x842038a1082)] ?_
  decide +kernel

theorem step85579 : Forces 13 101 10 [1,0,0,0,4,9,6,0,0,3,5,2] [] Required := by
  refine priced 10002 [(455,p 0x1964a41c420c21051e58e1882),(454,p 0x65321071638e1882),(3182,p 0x1321081638a1082)] ?_
  decide +kernel

theorem step85580 : Forces 13 101 10 [1,0,0,0,4,0,6,9,0,3,5,2] [] Required := by
  refine priced 9998 [(833,p 0x19312818939120c51e6962882),(834,p 0xd18c51238a1082),(833,p 0x631838a1082)] ?_
  decide +kernel

theorem step85581 : Forces 13 101 10 [1,0,0,0,4,0,6,0,9,3,5,2] [] Required := by
  refine priced 10000 [(357,p 0xc98839320c51e7962882),(238,p 0x990838f1cc51e58e1882),(1548,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step41326 : Forces 13 101 9 [1,0,0,0,4,0,6,0,0,3,5,2] [] Required := by
  refine splitGap ?_ step85575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step85576⟩, step85577⟩, step85578⟩, True.intro⟩, step85579⟩, True.intro⟩, step85580⟩, step85581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18684 : Forces 13 101 8 [1,0,0,0,4,0,6,0,0,3,5,2] [] Required := by
  refine advance 9 11 ?_ step41326
  decide +kernel

theorem step8607 : Forces 13 101 7 [1,0,0,0,4,0,6,0,0,3,5,2] [] Required := by
  refine advance 10 12 ?_ step18684
  decide +kernel

theorem step8608 : Forces 13 101 7 [1,0,0,0,4,0,0,6,0,3,5,2] [] Required := by
  refine priced 10002 [(313,p 0x3262505d120c51e6962882),(156,p 0x32625055120c51a6962882),(312,p 0x3262504d120c51a5922082),(313,p 0x325a5045120c51a58e1882),(1250,p 0xf18c61238a1082),(312,p 0x3c631838a1082)] ?_
  decide +kernel

theorem step8609 : Forces 13 101 7 [1,0,0,0,4,0,0,0,6,3,5,2] [] Required := by
  refine priced 20 [(1,p 0x1955320c51e7962882),(3,p 0x1344f18c51638e1882)] ?_
  decide +kernel

theorem step3271 : Forces 13 101 6 [1,0,0,0,4,0,0,0,0,3,5,2] [] Required := by
  refine splitGap ?_ step8602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8603⟩, step8604⟩, step8605⟩, True.intro⟩, step8606⟩, step8607⟩, step8608⟩, step8609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3272 : Forces 13 101 6 [1,0,0,0,0,4,0,0,0,3,0,2] [5] Required := by
  refine priced 18 [(1,p 0x3262d46594c939889e5962882),(1,p 0x3262d46534c839879a4922082),(1,p 0x3262d44d344739869638e1882)] ?_
  decide +kernel

theorem step18685 : Forces 13 101 8 [1,5,0,0,0,4,0,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step41327 : Forces 13 101 9 [1,5,7,0,0,4,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62278a41852082902),(1,p 0xc98b5194d320e61e68841842082102),(1,p 0xc98b5134d11ce61a2908)] ?_
  decide +kernel

theorem step41328 : Forces 13 101 9 [1,5,7,8,0,4,0,0,0,3,0,2] [] Required := by
  refine priced 9999 [(263,p 0x64c5a8caa990730f18a40c51852882942),(263,p 0x64c5a8caa890730f18a40c51852882942),(263,p 0xc98b51955120e61e3148),(790,p 0xc98b51555120e61a2948),(263,p 0xc98b5155511ce61a2948),(263,p 0xc98b5154d11ce61a2948)] ?_
  decide +kernel

theorem step41329 : Forces 13 101 9 [1,5,7,0,8,4,0,0,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step41330 : Forces 13 101 9 [1,5,7,0,0,4,8,0,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step85582 : Forces 13 101 10 [1,5,7,0,0,4,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step85583 : Forces 13 101 10 [1,5,7,9,0,4,0,8,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step85584 : Forces 13 101 10 [1,5,7,0,9,4,0,8,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step85585 : Forces 13 101 10 [1,5,7,0,0,4,9,8,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step85586 : Forces 13 101 10 [1,5,7,0,0,4,0,8,9,3,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step85587 : Forces 13 101 10 [1,5,7,0,0,4,0,8,0,3,9,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step41331 : Forces 13 101 9 [1,5,7,0,0,4,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85583⟩, step85584⟩, True.intro⟩, step85585⟩, True.intro⟩, step85586⟩, True.intro⟩, step85587⟩, True.intro⟩
  decide +kernel

theorem step41332 : Forces 13 101 9 [1,5,7,0,0,4,0,0,8,3,0,2] [] Required := by
  refine priced 10000 [(337,p 0x64c5a862d265528e62278c41862083102),(112,p 0x64c5a862d255520e61e68a41842082102),(506,p 0x64c5a862d255320e61e68a41842082102),(112,p 0x64c5a862d255320e61e58841842082102),(731,p 0x3262d44cf1ce61a2108)] ?_
  decide +kernel

theorem step41333 : Forces 13 101 9 [1,5,7,0,0,4,0,0,0,3,8,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step18686 : Forces 13 101 8 [1,5,7,0,0,4,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41328⟩, step41329⟩, True.intro⟩, step41330⟩, step41331⟩, step41332⟩, True.intro⟩, step41333⟩, True.intro⟩
  decide +kernel

theorem step41334 : Forces 13 101 9 [1,5,0,7,0,4,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step41335 : Forces 13 101 9 [1,5,8,7,0,4,0,0,0,3,0,2] [] Required := by
  refine priced 9999 [(263,p 0x64c5a8caa990730f18a40c51852882942),(263,p 0x64c5a8caa890730f18a40c51852882942),(263,p 0xc98b51955120e61e3148),(790,p 0xc98b51555120e61a2948),(263,p 0xc98b5155511ce61a2948),(263,p 0xc98b5154d11ce61a2948)] ?_
  decide +kernel

theorem step41336 : Forces 13 101 9 [1,5,0,7,8,4,0,0,0,3,0,2] [] Required := by
  refine priced 10003 [(440,p 0x64c5a8cb2a94730839441c834618830c2),(315,p 0x64c5a8cb2990730839441c834618830c2),(943,p 0x3262d45513c739818c6),(189,p 0xb5ac4210)] ?_
  decide +kernel

theorem step85588 : Forces 13 101 10 [1,5,0,7,0,4,8,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step85589 : Forces 13 101 10 [1,5,9,7,0,4,8,0,0,3,0,2] [] Required := by
  refine priced 10007 [(313,p 0x3262d465929071483111ca40e51862883142),(833,p 0x64c5a8aaa420e21061a2948),(1042,p 0x3262d455121071a2948)] ?_
  decide +kernel

theorem step85590 : Forces 13 101 10 [1,5,0,7,9,4,8,0,0,3,0,2] [] Required := by
  refine priced 10003 [(455,p 0x3262d4659290714830841442083c618830c2),(454,p 0xc98b51954841c420c2c418820c2),(909,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step146856 : Forces 13 101 11 [1,5,0,7,0,4,8,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146857 : Forces 13 101 11 [1,5,10,7,0,4,8,9,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step146858 : Forces 13 101 11 [1,5,0,7,10,4,8,9,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step146859 : Forces 13 101 11 [1,5,0,7,0,4,8,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step146860 : Forces 13 101 11 [1,5,0,7,0,4,8,9,0,3,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step85591 : Forces 13 101 10 [1,5,0,7,0,4,8,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step146856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146857⟩, True.intro⟩, step146858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146859⟩, True.intro⟩, step146860⟩, True.intro⟩
  decide +kernel

theorem step85592 : Forces 13 101 10 [1,5,0,7,0,4,8,0,9,3,0,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step85593 : Forces 13 101 10 [1,5,0,7,0,4,8,0,0,3,9,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step41337 : Forces 13 101 9 [1,5,0,7,0,4,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85589⟩, True.intro⟩, step85590⟩, True.intro⟩, True.intro⟩, step85591⟩, step85592⟩, True.intro⟩, step85593⟩, True.intro⟩
  decide +kernel

theorem step85594 : Forces 13 101 10 [1,5,0,7,0,4,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85595 : Forces 13 101 10 [1,5,9,7,0,4,0,8,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step85596 : Forces 13 101 10 [1,5,0,7,9,4,0,8,0,3,0,2] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step146861 : Forces 13 101 11 [1,5,0,7,0,4,9,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146862 : Forces 13 101 11 [1,5,10,7,0,4,9,8,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step146863 : Forces 13 101 11 [1,5,0,7,10,4,9,8,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step146864 : Forces 13 101 11 [1,5,0,7,0,4,9,8,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step146865 : Forces 13 101 11 [1,5,0,7,0,4,9,8,0,3,10,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step85597 : Forces 13 101 10 [1,5,0,7,0,4,9,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146862⟩, True.intro⟩, step146863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146864⟩, True.intro⟩, step146865⟩, True.intro⟩
  decide +kernel

theorem step85598 : Forces 13 101 10 [1,5,0,7,0,4,0,8,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step146866 : Forces 13 101 11 [1,5,0,7,0,4,0,8,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step146867 : Forces 13 101 11 [1,5,10,7,0,4,0,8,0,3,9,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step146868 : Forces 13 101 11 [1,5,0,7,10,4,0,8,0,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step146869 : Forces 13 101 11 [1,5,0,7,0,4,10,8,0,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step146870 : Forces 13 101 11 [1,5,0,7,0,4,0,8,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85599 : Forces 13 101 10 [1,5,0,7,0,4,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step146866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146867⟩, True.intro⟩, step146868⟩, True.intro⟩, step146869⟩, True.intro⟩, step146870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41338 : Forces 13 101 9 [1,5,0,7,0,4,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85595⟩, True.intro⟩, step85596⟩, True.intro⟩, step85597⟩, True.intro⟩, step85598⟩, True.intro⟩, step85599⟩, True.intro⟩
  decide +kernel

theorem step41339 : Forces 13 101 9 [1,5,0,7,0,4,0,0,8,3,0,2] [] Required := by
  refine priced 10001 [(313,p 0x64c5a862d265528e622394834518828c2),(312,p 0x64c5a862d255320e61e394824418820c2),(625,p 0x64c5a862d255120e61e314824418820c2),(312,p 0x64c5a862d25511ce61e314824318818c2)] ?_
  decide +kernel

theorem step85600 : Forces 13 101 10 [1,5,0,7,0,4,0,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85601 : Forces 13 101 10 [1,5,9,7,0,4,0,0,0,3,8,2] [] Required := by
  refine priced 10 [(1,p 0x195511ce61a3148),(2,p 0x134d11ce61a2948)] ?_
  decide +kernel

theorem step85602 : Forces 13 101 10 [1,5,0,7,9,4,0,0,0,3,8,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step85603 : Forces 13 101 10 [1,5,0,7,0,4,9,0,0,3,8,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step318412 : Forces 13 101 13 [1,5,0,7,0,4,0,9,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318413 : Forces 13 101 13 [1,5,12,7,0,4,0,9,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a3148),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step424168 : Forces 13 101 15 [1,5,0,7,12,4,0,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424169 : Forces 13 101 15 [1,5,14,7,12,4,0,9,0,3,8,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step424170 : Forces 13 101 15 [1,5,0,7,12,4,14,9,0,3,8,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step424171 : Forces 13 101 15 [1,5,0,7,12,4,0,9,14,3,8,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step387435 : Forces 13 101 14 [1,5,0,7,12,4,0,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step424168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424170⟩, True.intro⟩, step424171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318414 : Forces 13 101 13 [1,5,0,7,12,4,0,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387435
  decide +kernel

theorem step424172 : Forces 13 101 15 [1,5,0,7,0,4,12,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424173 : Forces 13 101 15 [1,5,14,7,0,4,12,9,0,3,8,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step424174 : Forces 13 101 15 [1,5,0,7,14,4,12,9,0,3,8,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step424175 : Forces 13 101 15 [1,5,0,7,0,4,12,9,14,3,8,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step387436 : Forces 13 101 14 [1,5,0,7,0,4,12,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step424172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424173⟩, True.intro⟩, step424174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318415 : Forces 13 101 13 [1,5,0,7,0,4,12,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387436
  decide +kernel

theorem step318416 : Forces 13 101 13 [1,5,0,7,0,4,0,9,12,3,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step225158 : Forces 13 101 12 [1,5,0,7,0,4,0,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step318412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318413⟩, True.intro⟩, step318414⟩, True.intro⟩, step318415⟩, True.intro⟩, step318416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146871 : Forces 13 101 11 [1,5,0,7,0,4,0,9,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225158
  decide +kernel

theorem step85604 : Forces 13 101 10 [1,5,0,7,0,4,0,9,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146871
  decide +kernel

theorem step85605 : Forces 13 101 10 [1,5,0,7,0,4,0,0,9,3,8,2] [] Required := by
  refine priced 10 [(1,p 0x5d324e61e394824418820c2),(1,p 0x4cf1ce61a314824318818c2)] ?_
  decide +kernel

theorem step41340 : Forces 13 101 9 [1,5,0,7,0,4,0,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step85600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85601⟩, True.intro⟩, step85602⟩, True.intro⟩, step85603⟩, step85604⟩, step85605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18687 : Forces 13 101 8 [1,5,0,7,0,4,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41335⟩, True.intro⟩, step41336⟩, True.intro⟩, step41337⟩, step41338⟩, step41339⟩, True.intro⟩, step41340⟩, True.intro⟩
  decide +kernel

theorem step41341 : Forces 13 101 9 [1,5,0,0,7,4,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step85606 : Forces 13 101 10 [1,5,8,0,7,4,0,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step85607 : Forces 13 101 10 [1,5,8,9,7,4,0,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step85608 : Forces 13 101 10 [1,5,8,0,7,4,9,0,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step146872 : Forces 13 101 11 [1,5,8,0,7,4,0,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146873 : Forces 13 101 11 [1,5,8,10,7,4,0,9,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step146874 : Forces 13 101 11 [1,5,8,0,7,4,10,9,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step146875 : Forces 13 101 11 [1,5,8,0,7,4,0,9,10,3,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step146876 : Forces 13 101 11 [1,5,8,0,7,4,0,9,0,3,10,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step85609 : Forces 13 101 10 [1,5,8,0,7,4,0,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step146872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146873⟩, True.intro⟩, True.intro⟩, step146874⟩, True.intro⟩, step146875⟩, True.intro⟩, step146876⟩, True.intro⟩
  decide +kernel

theorem step85610 : Forces 13 101 10 [1,5,8,0,7,4,0,0,9,3,0,2] [] Required := by
  refine priced 10000 [(567,p 0x3262d4316932a94730939478c41862083102),(178,p 0x3262d431692a88e730739468a41842082102),(283,p 0x19316a2678e73073942908),(532,p 0xc98b5133c73982108),(284,p 0xc98b5113c73982108)] ?_
  decide +kernel

theorem step85611 : Forces 13 101 10 [1,5,8,0,7,4,0,0,0,3,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step41342 : Forces 13 101 9 [1,5,8,0,7,4,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85607⟩, True.intro⟩, True.intro⟩, step85608⟩, step85609⟩, step85610⟩, True.intro⟩, step85611⟩, True.intro⟩
  decide +kernel

theorem step41343 : Forces 13 101 9 [1,5,0,8,7,4,0,0,0,3,0,2] [] Required := by
  refine priced 10003 [(440,p 0x64c5a8cb2a94730839441c834618830c2),(315,p 0x64c5a8cb2990730839441c834618830c2),(943,p 0x3262d45513c739818c6),(189,p 0xb5ac4210)] ?_
  decide +kernel

theorem step41344 : Forces 13 101 9 [1,5,0,0,7,4,8,0,0,3,0,2] [] Required := by
  refine priced 10005 [(104,p 0x64c5a8cb2620e29061482913c718838c2),(313,p 0x64c5a8cb2620e29061482913c618830c2),(625,p 0x19316a2a890838d1c318818c2),(833,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step85612 : Forces 13 101 10 [1,5,0,0,7,4,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step146877 : Forces 13 101 11 [1,5,9,0,7,4,0,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146878 : Forces 13 101 11 [1,5,9,10,7,4,0,8,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step146879 : Forces 13 101 11 [1,5,9,0,7,4,10,8,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step146880 : Forces 13 101 11 [1,5,9,0,7,4,0,8,10,3,0,2] [] Required := by
  refine priced 40 [(3,p 0x19316a18b48c5a0a92730839468c41862083102),(4,p 0x3262d44473982108),(1,p 0x39ce)] ?_
  decide +kernel

theorem step146881 : Forces 13 101 11 [1,5,9,0,7,4,0,8,0,3,10,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step85613 : Forces 13 101 10 [1,5,9,0,7,4,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146878⟩, True.intro⟩, True.intro⟩, step146879⟩, True.intro⟩, step146880⟩, True.intro⟩, step146881⟩, True.intro⟩
  decide +kernel

theorem step85614 : Forces 13 101 10 [1,5,0,9,7,4,0,8,0,3,0,2] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step85615 : Forces 13 101 10 [1,5,0,0,7,4,9,8,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85616 : Forces 13 101 10 [1,5,0,0,7,4,0,8,9,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d4316918b41528e610728f34518828c2),(238,p 0xc98b50c5a488e730d1c318818c2),(358,p 0x64c5a888e730b1c318818c2),(357,p 0x19316a0e738b1c318818c2)] ?_
  decide +kernel

theorem step85617 : Forces 13 101 10 [1,5,0,0,7,4,0,8,0,3,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step41345 : Forces 13 101 9 [1,5,0,0,7,4,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85613⟩, step85614⟩, True.intro⟩, True.intro⟩, step85615⟩, True.intro⟩, step85616⟩, True.intro⟩, step85617⟩, True.intro⟩
  decide +kernel

theorem step41346 : Forces 13 101 9 [1,5,0,0,7,4,0,0,8,3,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step41347 : Forces 13 101 9 [1,5,0,0,7,4,0,0,0,3,8,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step18688 : Forces 13 101 8 [1,5,0,0,7,4,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41342⟩, step41343⟩, True.intro⟩, True.intro⟩, step41344⟩, step41345⟩, step41346⟩, True.intro⟩, step41347⟩, True.intro⟩
  decide +kernel

end Pure13L101
