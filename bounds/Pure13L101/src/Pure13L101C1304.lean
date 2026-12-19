import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38166 : Forces 13 101 9 [1,5,0,0,4,0,3,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step80043 : Forces 13 101 10 [1,5,8,0,4,0,3,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step80044 : Forces 13 101 10 [1,5,8,9,4,0,3,0,7,0,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step80045 : Forces 13 101 10 [1,5,8,0,4,9,3,0,7,0,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step80046 : Forces 13 101 10 [1,5,8,0,4,0,3,9,7,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x32c98a48c520628e4c931478a41852082902),(1,p 0x32c98a48a520528e4c931478a41852082902)] ?_
  decide +kernel

theorem step140628 : Forces 13 101 11 [1,5,8,0,4,0,3,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step140629 : Forces 13 101 11 [1,5,8,10,4,0,3,0,7,9,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step140630 : Forces 13 101 11 [1,5,8,0,4,10,3,0,7,9,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step140631 : Forces 13 101 11 [1,5,8,0,4,0,3,10,7,9,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step218302 : Forces 13 101 12 [1,5,8,0,4,0,3,0,7,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step218303 : Forces 13 101 12 [1,5,8,11,4,0,3,0,7,9,10,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step218304 : Forces 13 101 12 [1,5,8,0,4,11,3,0,7,9,10,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step218305 : Forces 13 101 12 [1,5,8,0,4,0,3,11,7,9,10,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step140632 : Forces 13 101 11 [1,5,8,0,4,0,3,0,7,9,10,2] [] Required := by
  refine splitGap ?_ step218302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218303⟩, True.intro⟩, step218304⟩, True.intro⟩, step218305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80047 : Forces 13 101 10 [1,5,8,0,4,0,3,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step140628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140629⟩, True.intro⟩, step140630⟩, True.intro⟩, step140631⟩, True.intro⟩, True.intro⟩, step140632⟩, True.intro⟩
  decide +kernel

theorem step140633 : Forces 13 101 11 [1,5,8,0,4,0,3,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step140634 : Forces 13 101 11 [1,5,8,10,4,0,3,0,7,0,9,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step140635 : Forces 13 101 11 [1,5,8,0,4,10,3,0,7,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step140636 : Forces 13 101 11 [1,5,8,0,4,0,3,10,7,0,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step311451 : Forces 13 101 13 [1,5,8,0,4,0,3,0,7,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step311452 : Forces 13 101 13 [1,5,8,12,4,0,3,0,7,10,9,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step311453 : Forces 13 101 13 [1,5,8,0,4,12,3,0,7,10,9,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step311454 : Forces 13 101 13 [1,5,8,0,4,0,3,12,7,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step218306 : Forces 13 101 12 [1,5,8,0,4,0,3,0,7,10,9,2] [] Required := by
  refine splitGap ?_ step311451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311452⟩, True.intro⟩, step311453⟩, True.intro⟩, step311454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140637 : Forces 13 101 11 [1,5,8,0,4,0,3,0,7,10,9,2] [] Required := by
  refine advance 10 12 ?_ step218306
  decide +kernel

theorem step80048 : Forces 13 101 10 [1,5,8,0,4,0,3,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step140633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140634⟩, True.intro⟩, step140635⟩, True.intro⟩, step140636⟩, True.intro⟩, step140637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38167 : Forces 13 101 9 [1,5,8,0,4,0,3,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step80043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80044⟩, True.intro⟩, step80045⟩, True.intro⟩, step80046⟩, True.intro⟩, step80047⟩, step80048⟩, True.intro⟩
  decide +kernel

theorem step38168 : Forces 13 101 9 [1,5,0,8,4,0,3,0,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x65931492a520e4c831439882c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step38169 : Forces 13 101 9 [1,5,0,0,4,8,3,0,7,0,0,2] [] Required := by
  refine priced 40 [(2,p 0x659314932620e29061482913c718838c2),(3,p 0x1964a524890838b1c318818c2),(1,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step38170 : Forces 13 101 9 [1,5,0,0,4,0,3,8,7,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x659314918a40c51c992628f2c518828c2),(1,p 0x659314914a40a51c992628f2c518828c2),(2,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step80049 : Forces 13 101 10 [1,5,0,0,4,0,3,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step80050 : Forces 13 101 10 [1,5,9,0,4,0,3,0,7,8,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step80051 : Forces 13 101 10 [1,5,0,9,4,0,3,0,7,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d431692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step80052 : Forces 13 101 10 [1,5,0,0,4,9,3,0,7,8,0,2] [] Required := by
  refine priced 10006 [(139,p 0x3262d4316932620e31061482933c718838c2),(278,p 0x3262d4316932620e29061482913c718838c2),(1250,p 0x64c5a8890838b1c318818c2),(277,p 0xc5ac2108)] ?_
  decide +kernel

theorem step80053 : Forces 13 101 10 [1,5,0,0,4,0,3,9,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step140638 : Forces 13 101 11 [1,5,0,0,4,0,3,0,7,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step140639 : Forces 13 101 11 [1,5,10,0,4,0,3,0,7,8,9,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step311455 : Forces 13 101 13 [1,5,0,10,4,0,3,0,7,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311456 : Forces 13 101 13 [1,5,12,10,4,0,3,0,7,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step311457 : Forces 13 101 13 [1,5,0,10,4,12,3,0,7,8,9,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step311458 : Forces 13 101 13 [1,5,0,10,4,0,3,12,7,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step218307 : Forces 13 101 12 [1,5,0,10,4,0,3,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step311455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311456⟩, True.intro⟩, True.intro⟩, step311457⟩, True.intro⟩, step311458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140640 : Forces 13 101 11 [1,5,0,10,4,0,3,0,7,8,9,2] [] Required := by
  refine advance 10 12 ?_ step218307
  decide +kernel

theorem step140641 : Forces 13 101 11 [1,5,0,0,4,10,3,0,7,8,9,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step140642 : Forces 13 101 11 [1,5,0,0,4,0,3,10,7,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step80054 : Forces 13 101 10 [1,5,0,0,4,0,3,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step140638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140639⟩, step140640⟩, True.intro⟩, step140641⟩, True.intro⟩, step140642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38171 : Forces 13 101 9 [1,5,0,0,4,0,3,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step80049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80050⟩, step80051⟩, True.intro⟩, step80052⟩, True.intro⟩, step80053⟩, True.intro⟩, True.intro⟩, step80054⟩, True.intro⟩
  decide +kernel

theorem step80055 : Forces 13 101 10 [1,5,0,0,4,0,3,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step218308 : Forces 13 101 12 [1,5,9,0,4,0,3,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218309 : Forces 13 101 12 [1,5,9,11,4,0,3,0,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step218310 : Forces 13 101 12 [1,5,9,0,4,11,3,0,7,0,8,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step218311 : Forces 13 101 12 [1,5,9,0,4,0,3,11,7,0,8,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step311459 : Forces 13 101 13 [1,5,9,0,4,0,3,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step311460 : Forces 13 101 13 [1,5,9,12,4,0,3,0,7,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step311461 : Forces 13 101 13 [1,5,9,0,4,12,3,0,7,11,8,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step311462 : Forces 13 101 13 [1,5,9,0,4,0,3,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step218312 : Forces 13 101 12 [1,5,9,0,4,0,3,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step311459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311460⟩, True.intro⟩, step311461⟩, True.intro⟩, step311462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140643 : Forces 13 101 11 [1,5,9,0,4,0,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step218308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218309⟩, True.intro⟩, step218310⟩, True.intro⟩, step218311⟩, True.intro⟩, step218312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80056 : Forces 13 101 10 [1,5,9,0,4,0,3,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step140643
  decide +kernel

theorem step218313 : Forces 13 101 12 [1,5,0,9,4,0,3,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218314 : Forces 13 101 12 [1,5,11,9,4,0,3,0,7,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step218315 : Forces 13 101 12 [1,5,0,9,4,11,3,0,7,0,8,2] [] Required := by
  refine priced 10005 [(455,p 0xc98a49931071483094144a083c718838c2),(454,p 0x3262924c941c420c2c418820c2)] ?_
  decide +kernel

theorem step218316 : Forces 13 101 12 [1,5,0,9,4,0,3,11,7,0,8,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step311463 : Forces 13 101 13 [1,5,0,9,4,0,3,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311464 : Forces 13 101 13 [1,5,12,9,4,0,3,0,7,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step311465 : Forces 13 101 13 [1,5,0,9,4,12,3,0,7,11,8,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step311466 : Forces 13 101 13 [1,5,0,9,4,0,3,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step218317 : Forces 13 101 12 [1,5,0,9,4,0,3,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step311463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311464⟩, True.intro⟩, True.intro⟩, step311465⟩, True.intro⟩, step311466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140644 : Forces 13 101 11 [1,5,0,9,4,0,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step218313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218314⟩, True.intro⟩, True.intro⟩, step218315⟩, True.intro⟩, step218316⟩, True.intro⟩, step218317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80057 : Forces 13 101 10 [1,5,0,9,4,0,3,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step140644
  decide +kernel

theorem step218318 : Forces 13 101 12 [1,5,0,0,4,9,3,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step218319 : Forces 13 101 12 [1,5,11,0,4,9,3,0,7,0,8,2] [] Required := by
  refine collision 1 3 4 7 16 ?_
  decide +kernel

theorem step218320 : Forces 13 101 12 [1,5,0,11,4,9,3,0,7,0,8,2] [] Required := by
  refine priced 10005 [(455,p 0xc98a49931071483094144a083c718838c2),(454,p 0x3262924c941c420c2c418820c2)] ?_
  decide +kernel

theorem step218321 : Forces 13 101 12 [1,5,0,0,4,9,3,11,7,0,8,2] [] Required := by
  refine priced 10008 [(455,p 0xc98a48c520628e314614a2933c718838c2),(909,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step421406 : Forces 13 101 15 [1,5,0,0,4,9,3,0,7,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step421407 : Forces 13 101 15 [1,5,14,0,4,9,3,0,7,11,8,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step421408 : Forces 13 101 15 [1,5,0,14,4,9,3,0,7,11,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step421409 : Forces 13 101 15 [1,5,0,0,4,9,3,14,7,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step382755 : Forces 13 101 14 [1,5,0,0,4,9,3,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step421406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421407⟩, step421408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311467 : Forces 13 101 13 [1,5,0,0,4,9,3,0,7,11,8,2] [] Required := by
  refine advance 4 6 ?_ step382755
  decide +kernel

theorem step218322 : Forces 13 101 12 [1,5,0,0,4,9,3,0,7,11,8,2] [] Required := by
  refine advance 5 7 ?_ step311467
  decide +kernel

theorem step140645 : Forces 13 101 11 [1,5,0,0,4,9,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step218318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218319⟩, step218320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218321⟩, True.intro⟩, step218322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80058 : Forces 13 101 10 [1,5,0,0,4,9,3,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step140645
  decide +kernel

theorem step80059 : Forces 13 101 10 [1,5,0,0,4,0,3,9,7,0,8,2] [] Required := by
  refine priced 10005 [(385,p 0x19314918a40c51c992628f34518828c2),(192,p 0x19314918a40c51c992628f2c518828c2),(385,p 0x19314914a40a51c992628f2c518828c2),(961,p 0x18c6)] ?_
  decide +kernel

theorem step218323 : Forces 13 101 12 [1,5,0,0,4,0,3,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step218324 : Forces 13 101 12 [1,5,11,0,4,0,3,0,7,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step311468 : Forces 13 101 13 [1,5,0,11,4,0,3,0,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311469 : Forces 13 101 13 [1,5,12,11,4,0,3,0,7,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step311470 : Forces 13 101 13 [1,5,0,11,4,12,3,0,7,9,8,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step311471 : Forces 13 101 13 [1,5,0,11,4,0,3,12,7,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step218325 : Forces 13 101 12 [1,5,0,11,4,0,3,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step311468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311469⟩, True.intro⟩, True.intro⟩, step311470⟩, True.intro⟩, step311471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218326 : Forces 13 101 12 [1,5,0,0,4,11,3,0,7,9,8,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step218327 : Forces 13 101 12 [1,5,0,0,4,0,3,11,7,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step140646 : Forces 13 101 11 [1,5,0,0,4,0,3,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step218323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218324⟩, step218325⟩, True.intro⟩, step218326⟩, True.intro⟩, step218327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80060 : Forces 13 101 10 [1,5,0,0,4,0,3,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step140646
  decide +kernel

theorem step38172 : Forces 13 101 9 [1,5,0,0,4,0,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step80055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80056⟩, step80057⟩, True.intro⟩, step80058⟩, True.intro⟩, step80059⟩, True.intro⟩, step80060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17118 : Forces 13 101 8 [1,5,0,0,4,0,3,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step38166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38167⟩, step38168⟩, True.intro⟩, step38169⟩, True.intro⟩, step38170⟩, True.intro⟩, step38171⟩, step38172⟩, True.intro⟩
  decide +kernel

theorem step38173 : Forces 13 101 9 [1,5,0,0,4,0,3,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step80061 : Forces 13 101 10 [1,5,8,0,4,0,3,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step80062 : Forces 13 101 10 [1,5,8,9,4,0,3,0,0,7,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step80063 : Forces 13 101 10 [1,5,8,0,4,9,3,0,0,7,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step140647 : Forces 13 101 11 [1,5,8,0,4,0,3,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step140648 : Forces 13 101 11 [1,5,8,10,4,0,3,9,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step140649 : Forces 13 101 11 [1,5,8,0,4,10,3,9,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step140650 : Forces 13 101 11 [1,5,8,0,4,0,3,9,10,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a862d244731458a41842082102),(1,p 0xc98b5111cc5162906)] ?_
  decide +kernel

theorem step140651 : Forces 13 101 11 [1,5,8,0,4,0,3,9,0,7,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step80064 : Forces 13 101 10 [1,5,8,0,4,0,3,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step140647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140648⟩, True.intro⟩, step140649⟩, True.intro⟩, True.intro⟩, step140650⟩, True.intro⟩, step140651⟩, True.intro⟩
  decide +kernel

theorem step140652 : Forces 13 101 11 [1,5,8,0,4,0,3,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step140653 : Forces 13 101 11 [1,5,8,10,4,0,3,0,9,7,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step140654 : Forces 13 101 11 [1,5,8,0,4,10,3,0,9,7,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step140655 : Forces 13 101 11 [1,5,8,0,4,0,3,10,9,7,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step218328 : Forces 13 101 12 [1,5,8,0,4,0,3,0,9,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step218329 : Forces 13 101 12 [1,5,8,11,4,0,3,0,9,7,10,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step218330 : Forces 13 101 12 [1,5,8,0,4,11,3,0,9,7,10,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step218331 : Forces 13 101 12 [1,5,8,0,4,0,3,11,9,7,10,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step140656 : Forces 13 101 11 [1,5,8,0,4,0,3,0,9,7,10,2] [] Required := by
  refine splitGap ?_ step218328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218329⟩, True.intro⟩, step218330⟩, True.intro⟩, step218331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80065 : Forces 13 101 10 [1,5,8,0,4,0,3,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step140652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140653⟩, True.intro⟩, step140654⟩, True.intro⟩, step140655⟩, True.intro⟩, True.intro⟩, step140656⟩, True.intro⟩
  decide +kernel

theorem step140657 : Forces 13 101 11 [1,5,8,0,4,0,3,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step140658 : Forces 13 101 11 [1,5,8,10,4,0,3,0,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step140659 : Forces 13 101 11 [1,5,8,0,4,10,3,0,0,7,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step140660 : Forces 13 101 11 [1,5,8,0,4,0,3,10,0,7,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step311472 : Forces 13 101 13 [1,5,8,0,4,0,3,0,10,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step311473 : Forces 13 101 13 [1,5,8,12,4,0,3,0,10,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step311474 : Forces 13 101 13 [1,5,8,0,4,12,3,0,10,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step311475 : Forces 13 101 13 [1,5,8,0,4,0,3,12,10,7,9,2] [] Required := by
  refine priced 20 [(1,p 0x44831458a41852082902),(2,p 0x44731458a41842082102),(4,p 0x318c)] ?_
  decide +kernel

theorem step218332 : Forces 13 101 12 [1,5,8,0,4,0,3,0,10,7,9,2] [] Required := by
  refine splitGap ?_ step311472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311473⟩, True.intro⟩, step311474⟩, True.intro⟩, step311475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140661 : Forces 13 101 11 [1,5,8,0,4,0,3,0,10,7,9,2] [] Required := by
  refine advance 10 12 ?_ step218332
  decide +kernel

theorem step80066 : Forces 13 101 10 [1,5,8,0,4,0,3,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step140657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140658⟩, True.intro⟩, step140659⟩, True.intro⟩, step140660⟩, step140661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38174 : Forces 13 101 9 [1,5,8,0,4,0,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step80061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80062⟩, True.intro⟩, step80063⟩, True.intro⟩, step80064⟩, step80065⟩, True.intro⟩, step80066⟩, True.intro⟩
  decide +kernel

theorem step38175 : Forces 13 101 9 [1,5,0,8,4,0,3,0,0,7,0,2] [] Required := by
  refine priced 10004 [(127,p 0x64c5a8cb2620e549314418834518828c2),(949,p 0x64c5a8caa520e44831439882c518828c2),(190,p 0x64c5a8aa2420e3c731418c6),(126,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step38176 : Forces 13 101 9 [1,5,0,0,4,8,3,0,0,7,0,2] [] Required := by
  refine priced 9999 [(476,p 0x64c5a8cb2620e29061482913c718838c2),(953,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step80067 : Forces 13 101 10 [1,5,0,0,4,0,3,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step140662 : Forces 13 101 11 [1,5,9,0,4,0,3,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step140663 : Forces 13 101 11 [1,5,9,10,4,0,3,8,0,7,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step140664 : Forces 13 101 11 [1,5,9,0,4,10,3,8,0,7,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step140665 : Forces 13 101 11 [1,5,9,0,4,0,3,8,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step382756 : Forces 13 101 14 [1,5,9,0,4,0,3,8,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step382757 : Forces 13 101 14 [1,5,9,13,4,0,3,8,0,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step382758 : Forces 13 101 14 [1,5,9,0,4,13,3,8,0,7,10,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step382759 : Forces 13 101 14 [1,5,9,0,4,0,3,8,13,7,10,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831478a41852082902),(834,p 0x3c63142908)] ?_
  decide +kernel

theorem step311476 : Forces 13 101 13 [1,5,9,0,4,0,3,8,0,7,10,2] [] Required := by
  refine splitGap ?_ step382756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382757⟩, True.intro⟩, step382758⟩, True.intro⟩, True.intro⟩, step382759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218333 : Forces 13 101 12 [1,5,9,0,4,0,3,8,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step311476
  decide +kernel

theorem step140666 : Forces 13 101 11 [1,5,9,0,4,0,3,8,0,7,10,2] [] Required := by
  refine advance 6 8 ?_ step218333
  decide +kernel

theorem step80068 : Forces 13 101 10 [1,5,9,0,4,0,3,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step140662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140663⟩, True.intro⟩, step140664⟩, True.intro⟩, True.intro⟩, step140665⟩, True.intro⟩, step140666⟩, True.intro⟩
  decide +kernel

theorem step80069 : Forces 13 101 10 [1,5,0,9,4,0,3,8,0,7,0,2] [] Required := by
  refine priced 10000 [(139,p 0x3262d464c4a0624e4c831441882c518828c2),(139,p 0x3262d464c4a05a4e44831441882c518828c2),(694,p 0x3262d464a4a0524e44831441882c518828c2),(139,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step80070 : Forces 13 101 10 [1,5,0,0,4,9,3,8,0,7,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0624e31261492913c718838c2),(238,p 0x64c5a8c94940f24318818c2),(238,p 0x19316a14948f24318818c2),(238,p 0x19316a14948d24318818c2),(596,p 0x19316a1494891c318818c2)] ?_
  decide +kernel

theorem step80071 : Forces 13 101 10 [1,5,0,0,4,0,3,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step80072 : Forces 13 101 10 [1,5,0,0,4,0,3,8,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step38177 : Forces 13 101 9 [1,5,0,0,4,0,3,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step80067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80068⟩, step80069⟩, True.intro⟩, step80070⟩, True.intro⟩, True.intro⟩, step80071⟩, True.intro⟩, step80072⟩, True.intro⟩
  decide +kernel

theorem step80073 : Forces 13 101 10 [1,5,0,0,4,0,3,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step80074 : Forces 13 101 10 [1,5,9,0,4,0,3,0,8,7,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step80075 : Forces 13 101 10 [1,5,0,9,4,0,3,0,8,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d431692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step80076 : Forces 13 101 10 [1,5,0,0,4,9,3,0,8,7,0,2] [] Required := by
  refine priced 10006 [(139,p 0x3262d4316932620e31061482933c718838c2),(278,p 0x3262d4316932620e29061482913c718838c2),(1250,p 0x64c5a8890838b1c318818c2),(277,p 0xc5ac2108)] ?_
  decide +kernel

theorem step80077 : Forces 13 101 10 [1,5,0,0,4,0,3,9,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step140667 : Forces 13 101 11 [1,5,0,0,4,0,3,0,8,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step140668 : Forces 13 101 11 [1,5,10,0,4,0,3,0,8,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step311477 : Forces 13 101 13 [1,5,0,10,4,0,3,0,8,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311478 : Forces 13 101 13 [1,5,12,10,4,0,3,0,8,7,9,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step311479 : Forces 13 101 13 [1,5,0,10,4,12,3,0,8,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step311480 : Forces 13 101 13 [1,5,0,10,4,0,3,12,8,7,9,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step218334 : Forces 13 101 12 [1,5,0,10,4,0,3,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step311477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311478⟩, True.intro⟩, True.intro⟩, step311479⟩, True.intro⟩, step311480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140669 : Forces 13 101 11 [1,5,0,10,4,0,3,0,8,7,9,2] [] Required := by
  refine advance 10 12 ?_ step218334
  decide +kernel

theorem step140670 : Forces 13 101 11 [1,5,0,0,4,10,3,0,8,7,9,2] [] Required := by
  refine priced 10000 [(3333,p 0x890838b1c318818c2),(1667,p 0x44841c2908)] ?_
  decide +kernel

theorem step140671 : Forces 13 101 11 [1,5,0,0,4,0,3,10,8,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step80078 : Forces 13 101 10 [1,5,0,0,4,0,3,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step140667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140668⟩, step140669⟩, True.intro⟩, step140670⟩, True.intro⟩, step140671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38178 : Forces 13 101 9 [1,5,0,0,4,0,3,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step80073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80074⟩, step80075⟩, True.intro⟩, step80076⟩, True.intro⟩, step80077⟩, True.intro⟩, True.intro⟩, step80078⟩, True.intro⟩
  decide +kernel

theorem step80079 : Forces 13 101 10 [1,5,0,0,4,0,3,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step80080 : Forces 13 101 10 [1,5,9,0,4,0,3,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step218335 : Forces 13 101 12 [1,5,0,9,4,0,3,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218336 : Forces 13 101 12 [1,5,11,9,4,0,3,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step218337 : Forces 13 101 12 [1,5,0,9,4,11,3,0,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step311481 : Forces 13 101 13 [1,5,0,9,4,0,3,11,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step311482 : Forces 13 101 13 [1,5,12,9,4,0,3,11,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step311483 : Forces 13 101 13 [1,5,0,9,4,12,3,11,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step311484 : Forces 13 101 13 [1,5,0,9,4,0,3,11,12,7,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831441882c518828c2)] ?_
  decide +kernel

theorem step218338 : Forces 13 101 12 [1,5,0,9,4,0,3,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step311481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311482⟩, True.intro⟩, True.intro⟩, step311483⟩, True.intro⟩, True.intro⟩, step311484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311485 : Forces 13 101 13 [1,5,0,9,4,0,3,0,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311486 : Forces 13 101 13 [1,5,12,9,4,0,3,0,11,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step311487 : Forces 13 101 13 [1,5,0,9,4,12,3,0,11,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step311488 : Forces 13 101 13 [1,5,0,9,4,0,3,12,11,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step218339 : Forces 13 101 12 [1,5,0,9,4,0,3,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step311485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311486⟩, True.intro⟩, True.intro⟩, step311487⟩, True.intro⟩, step311488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140672 : Forces 13 101 11 [1,5,0,9,4,0,3,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step218335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218336⟩, True.intro⟩, True.intro⟩, step218337⟩, True.intro⟩, step218338⟩, step218339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80081 : Forces 13 101 10 [1,5,0,9,4,0,3,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step140672
  decide +kernel

theorem step80082 : Forces 13 101 10 [1,5,0,0,4,9,3,0,0,7,8,2] [] Required := by
  refine priced 10001 [(1429,p 0x2e990838b1c318818c2),(1428,p 0x2a890838b1c318818c2),(1429,p 0x4d121071618c6)] ?_
  decide +kernel

theorem step218340 : Forces 13 101 12 [1,5,0,0,4,0,3,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step218341 : Forces 13 101 12 [1,5,11,0,4,0,3,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step218342 : Forces 13 101 12 [1,5,0,11,4,0,3,9,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step218343 : Forces 13 101 12 [1,5,0,0,4,11,3,9,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step218344 : Forces 13 101 12 [1,5,0,0,4,0,3,9,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step140673 : Forces 13 101 11 [1,5,0,0,4,0,3,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step218340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218341⟩, step218342⟩, True.intro⟩, step218343⟩, True.intro⟩, True.intro⟩, step218344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80083 : Forces 13 101 10 [1,5,0,0,4,0,3,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step140673
  decide +kernel

theorem step218345 : Forces 13 101 12 [1,5,0,0,4,0,3,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step218346 : Forces 13 101 12 [1,5,11,0,4,0,3,0,9,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step218347 : Forces 13 101 12 [1,5,0,11,4,0,3,0,9,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step218348 : Forces 13 101 12 [1,5,0,0,4,11,3,0,9,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step218349 : Forces 13 101 12 [1,5,0,0,4,0,3,11,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step140674 : Forces 13 101 11 [1,5,0,0,4,0,3,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step218345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218346⟩, step218347⟩, True.intro⟩, step218348⟩, True.intro⟩, step218349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80084 : Forces 13 101 10 [1,5,0,0,4,0,3,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step140674
  decide +kernel

theorem step38179 : Forces 13 101 9 [1,5,0,0,4,0,3,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step80079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80080⟩, step80081⟩, True.intro⟩, step80082⟩, True.intro⟩, step80083⟩, step80084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17119 : Forces 13 101 8 [1,5,0,0,4,0,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step38173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38174⟩, step38175⟩, True.intro⟩, step38176⟩, True.intro⟩, step38177⟩, step38178⟩, True.intro⟩, step38179⟩, True.intro⟩
  decide +kernel

end Pure13L101
