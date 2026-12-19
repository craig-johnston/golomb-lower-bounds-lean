import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32672 : Forces 13 101 9 [1,3,7,0,0,0,5,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step32673 : Forces 13 101 9 [1,3,7,8,0,0,5,0,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step69931 : Forces 13 101 10 [1,3,7,0,8,0,5,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step69932 : Forces 13 101 10 [1,3,7,9,8,0,5,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step291897 : Forces 13 101 13 [1,3,7,0,8,9,5,0,6,0,0,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step291898 : Forces 13 101 13 [1,3,7,12,8,9,5,0,6,0,0,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step291899 : Forces 13 101 13 [1,3,7,0,8,9,5,12,6,0,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step291900 : Forces 13 101 13 [1,3,7,0,8,9,5,0,6,12,0,2] [] Required := by
  refine priced 9998 [(714,p 0x19316a18b495290712830841478a41852082902),(357,p 0x62d64c841c2108),(2500,p 0x18b5884202108)] ?_
  decide +kernel

theorem step291901 : Forces 13 101 13 [1,3,7,0,8,9,5,0,6,0,12,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step201335 : Forces 13 101 12 [1,3,7,0,8,9,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step291897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step291898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291899⟩, True.intro⟩, step291900⟩, step291901⟩, True.intro⟩
  decide +kernel

theorem step127214 : Forces 13 101 11 [1,3,7,0,8,9,5,0,6,0,0,2] [] Required := by
  refine advance 0 3 ?_ step201335
  decide +kernel

theorem step69933 : Forces 13 101 10 [1,3,7,0,8,9,5,0,6,0,0,2] [] Required := by
  refine advance 1 3 ?_ step127214
  decide +kernel

theorem step69934 : Forces 13 101 10 [1,3,7,0,8,0,5,9,6,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a48c520528e4c931478a41852082902),(1667,p 0xc94a5063182108)] ?_
  decide +kernel

theorem step291902 : Forces 13 101 13 [1,3,7,0,8,0,5,0,6,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step291903 : Forces 13 101 13 [1,3,7,12,8,0,5,0,6,9,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b493250722398a),(1,p 0xc98b513250722398a)] ?_
  decide +kernel

theorem step370790 : Forces 13 101 14 [1,3,7,0,8,12,5,0,6,9,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step370791 : Forces 13 101 14 [1,3,7,13,8,12,5,0,6,9,0,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step370792 : Forces 13 101 14 [1,3,7,0,8,12,5,13,6,9,0,2] [] Required := by
  refine priced 9998 [(833,p 0xc98b50c5a468a41852082902),(2500,p 0xc5ac2108)] ?_
  decide +kernel

theorem step370793 : Forces 13 101 14 [1,3,7,0,8,12,5,0,6,9,13,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step291904 : Forces 13 101 13 [1,3,7,0,8,12,5,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step370790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370792⟩, True.intro⟩, True.intro⟩, step370793⟩, True.intro⟩
  decide +kernel

theorem step291905 : Forces 13 101 13 [1,3,7,0,8,0,5,12,6,9,0,2] [] Required := by
  refine priced 10001 [(769,p 0x64c5a862d24c831468a41852082902),(385,p 0x64c5a862d244831458a41852082902),(1538,p 0xc5ac318c)] ?_
  decide +kernel

theorem step370794 : Forces 13 101 14 [1,3,7,0,8,0,5,0,6,9,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step370795 : Forces 13 101 14 [1,3,7,13,8,0,5,0,6,9,12,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step370796 : Forces 13 101 14 [1,3,7,0,8,13,5,0,6,9,12,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step370797 : Forces 13 101 14 [1,3,7,0,8,0,5,13,6,9,12,2] [] Required := by
  refine priced 8 [(1,p 0x44731458a41852082902),(3,p 0x318c)] ?_
  decide +kernel

theorem step291906 : Forces 13 101 13 [1,3,7,0,8,0,5,0,6,9,12,2] [] Required := by
  refine splitGap ?_ step370794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370795⟩, True.intro⟩, step370796⟩, True.intro⟩, step370797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201336 : Forces 13 101 12 [1,3,7,0,8,0,5,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step291902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step291903⟩, True.intro⟩, step291904⟩, True.intro⟩, step291905⟩, True.intro⟩, True.intro⟩, step291906⟩, True.intro⟩
  decide +kernel

theorem step127215 : Forces 13 101 11 [1,3,7,0,8,0,5,0,6,9,0,2] [] Required := by
  refine advance 0 3 ?_ step201336
  decide +kernel

theorem step69935 : Forces 13 101 10 [1,3,7,0,8,0,5,0,6,9,0,2] [] Required := by
  refine advance 1 3 ?_ step127215
  decide +kernel

theorem step69936 : Forces 13 101 10 [1,3,7,0,8,0,5,0,6,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32674 : Forces 13 101 9 [1,3,7,0,8,0,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step69931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69932⟩, True.intro⟩, step69933⟩, True.intro⟩, step69934⟩, True.intro⟩, step69935⟩, step69936⟩, True.intro⟩
  decide +kernel

theorem step69937 : Forces 13 101 10 [1,3,7,0,0,8,5,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step69938 : Forces 13 101 10 [1,3,7,9,0,8,5,0,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x6593149264a0e21061e3148),(1,p 0x6592949264a0e21061e3148)] ?_
  decide +kernel

theorem step69939 : Forces 13 101 10 [1,3,7,0,9,8,5,0,6,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a495290712830841478c41852082902),(834,p 0x32a94a4884202108),(1666,p 0x64a5284210)] ?_
  decide +kernel

theorem step69940 : Forces 13 101 10 [1,3,7,0,0,8,5,9,6,0,0,2] [] Required := by
  refine priced 10001 [(714,p 0x1964c524529029472258841842082102),(1072,p 0x65729491e58841842082102),(1071,p 0x19294a1a2108)] ?_
  decide +kernel

theorem step69941 : Forces 13 101 10 [1,3,7,0,0,8,5,0,6,9,0,2] [] Required := by
  refine priced 10005 [(313,p 0x3262d431692a520e25062278c41852082902),(625,p 0x3262d431692a520e25061e68a41842082102),(2187,p 0x62d62108162108),(625,p 0x294a)] ?_
  decide +kernel

theorem step69942 : Forces 13 101 10 [1,3,7,0,0,8,5,0,6,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32675 : Forces 13 101 9 [1,3,7,0,0,8,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step69937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69938⟩, step69939⟩, True.intro⟩, True.intro⟩, step69940⟩, True.intro⟩, step69941⟩, step69942⟩, True.intro⟩
  decide +kernel

theorem step32676 : Forces 13 101 9 [1,3,7,0,0,0,5,8,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314914a40a51c99e58a41852082902),(1,p 0x64a52879a2108)] ?_
  decide +kernel

theorem step32677 : Forces 13 101 9 [1,3,7,0,0,0,5,0,6,8,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d254a41c89e68a41852082902),(833,p 0x64c5a862d254941c89e58841842082102),(417,p 0x64c5a862d254941c79e58841842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step32678 : Forces 13 101 9 [1,3,7,0,0,0,5,0,6,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14548 : Forces 13 101 8 [1,3,7,0,0,0,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step32672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32673⟩, step32674⟩, step32675⟩, True.intro⟩, step32676⟩, True.intro⟩, step32677⟩, step32678⟩, True.intro⟩
  decide +kernel

theorem step32679 : Forces 13 101 9 [1,3,0,7,0,0,5,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step32680 : Forces 13 101 9 [1,3,8,7,0,0,5,0,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step69943 : Forces 13 101 10 [1,3,0,7,8,0,5,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step69944 : Forces 13 101 10 [1,3,9,7,8,0,5,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step127216 : Forces 13 101 11 [1,3,0,7,8,9,5,0,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step127217 : Forces 13 101 11 [1,3,10,7,8,9,5,0,6,0,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step127218 : Forces 13 101 11 [1,3,0,7,8,9,5,10,6,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step127219 : Forces 13 101 11 [1,3,0,7,8,9,5,0,6,10,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step201337 : Forces 13 101 12 [1,3,0,7,8,9,5,0,6,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step201338 : Forces 13 101 12 [1,3,11,7,8,9,5,0,6,0,10,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step201339 : Forces 13 101 12 [1,3,0,7,8,9,5,11,6,0,10,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step201340 : Forces 13 101 12 [1,3,0,7,8,9,5,0,6,11,10,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step127220 : Forces 13 101 11 [1,3,0,7,8,9,5,0,6,0,10,2] [] Required := by
  refine splitGap ?_ step201337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201339⟩, True.intro⟩, step201340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69945 : Forces 13 101 10 [1,3,0,7,8,9,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step127216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127218⟩, True.intro⟩, step127219⟩, step127220⟩, True.intro⟩
  decide +kernel

theorem step69946 : Forces 13 101 10 [1,3,0,7,8,0,5,9,6,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step69947 : Forces 13 101 10 [1,3,0,7,8,0,5,0,6,9,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step127221 : Forces 13 101 11 [1,3,0,7,8,0,5,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step127222 : Forces 13 101 11 [1,3,10,7,8,0,5,0,6,0,9,2] [] Required := by
  refine priced 33 [(2,p 0x193149264a0e4473143188),(5,p 0xc94a49325071e318a),(1,p 0x52944c841c398c)] ?_
  decide +kernel

theorem step127223 : Forces 13 101 11 [1,3,0,7,8,10,5,0,6,0,9,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step127224 : Forces 13 101 11 [1,3,0,7,8,0,5,10,6,0,9,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step291907 : Forces 13 101 13 [1,3,0,7,8,0,5,0,6,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291908 : Forces 13 101 13 [1,3,12,7,8,0,5,0,6,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step291909 : Forces 13 101 13 [1,3,0,7,8,12,5,0,6,10,9,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step291910 : Forces 13 101 13 [1,3,0,7,8,0,5,12,6,10,9,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step201341 : Forces 13 101 12 [1,3,0,7,8,0,5,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step291907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291908⟩, True.intro⟩, True.intro⟩, step291909⟩, True.intro⟩, step291910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127225 : Forces 13 101 11 [1,3,0,7,8,0,5,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step201341
  decide +kernel

theorem step69948 : Forces 13 101 10 [1,3,0,7,8,0,5,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step127221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127222⟩, True.intro⟩, True.intro⟩, step127223⟩, True.intro⟩, step127224⟩, True.intro⟩, step127225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32681 : Forces 13 101 9 [1,3,0,7,8,0,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step69943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69944⟩, True.intro⟩, True.intro⟩, step69945⟩, True.intro⟩, step69946⟩, True.intro⟩, step69947⟩, step69948⟩, True.intro⟩
  decide +kernel

theorem step69949 : Forces 13 101 10 [1,3,0,7,0,8,5,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step69950 : Forces 13 101 10 [1,3,9,7,0,8,5,0,6,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step127226 : Forces 13 101 11 [1,3,0,7,9,8,5,0,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step127227 : Forces 13 101 11 [1,3,10,7,9,8,5,0,6,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step127228 : Forces 13 101 11 [1,3,0,7,9,8,5,10,6,0,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step127229 : Forces 13 101 11 [1,3,0,7,9,8,5,0,6,10,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step201342 : Forces 13 101 12 [1,3,0,7,9,8,5,0,6,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step201343 : Forces 13 101 12 [1,3,11,7,9,8,5,0,6,0,10,2] [] Required := by
  refine collision 0 4 4 7 22 ?_
  decide +kernel

theorem step201344 : Forces 13 101 12 [1,3,0,7,9,8,5,11,6,0,10,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step201345 : Forces 13 101 12 [1,3,0,7,9,8,5,0,6,11,10,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step127230 : Forces 13 101 11 [1,3,0,7,9,8,5,0,6,0,10,2] [] Required := by
  refine splitGap ?_ step201342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201344⟩, True.intro⟩, step201345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69951 : Forces 13 101 10 [1,3,0,7,9,8,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step127226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127228⟩, True.intro⟩, step127229⟩, step127230⟩, True.intro⟩
  decide +kernel

theorem step69952 : Forces 13 101 10 [1,3,0,7,0,8,5,9,6,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x1964c524529029472239482c418820c2),(1,p 0xcb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step69953 : Forces 13 101 10 [1,3,0,7,0,8,5,0,6,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step127231 : Forces 13 101 11 [1,3,0,7,0,8,5,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step127232 : Forces 13 101 11 [1,3,10,7,0,8,5,0,6,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step291911 : Forces 13 101 13 [1,3,0,7,10,8,5,0,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291912 : Forces 13 101 13 [1,3,12,7,10,8,5,0,6,0,9,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step291913 : Forces 13 101 13 [1,3,0,7,10,8,5,12,6,0,9,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step291914 : Forces 13 101 13 [1,3,0,7,10,8,5,0,6,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step201346 : Forces 13 101 12 [1,3,0,7,10,8,5,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step291911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291913⟩, True.intro⟩, step291914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127233 : Forces 13 101 11 [1,3,0,7,10,8,5,0,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step201346
  decide +kernel

theorem step291915 : Forces 13 101 13 [1,3,0,7,0,8,5,10,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step291916 : Forces 13 101 13 [1,3,12,7,0,8,5,10,6,0,9,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step291917 : Forces 13 101 13 [1,3,0,7,12,8,5,10,6,0,9,2] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c528c3c718838c2),(1333,p 0x5294)] ?_
  decide +kernel

theorem step291918 : Forces 13 101 13 [1,3,0,7,0,8,5,10,6,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step201347 : Forces 13 101 12 [1,3,0,7,0,8,5,10,6,0,9,2] [] Required := by
  refine splitGap ?_ step291915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291916⟩, True.intro⟩, step291917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127234 : Forces 13 101 11 [1,3,0,7,0,8,5,10,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step201347
  decide +kernel

theorem step291919 : Forces 13 101 13 [1,3,0,7,0,8,5,0,6,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step291920 : Forces 13 101 13 [1,3,12,7,0,8,5,0,6,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step291921 : Forces 13 101 13 [1,3,0,7,12,8,5,0,6,10,9,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step291922 : Forces 13 101 13 [1,3,0,7,0,8,5,12,6,10,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step201348 : Forces 13 101 12 [1,3,0,7,0,8,5,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step291919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291920⟩, True.intro⟩, step291921⟩, True.intro⟩, True.intro⟩, step291922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127235 : Forces 13 101 11 [1,3,0,7,0,8,5,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step201348
  decide +kernel

theorem step69954 : Forces 13 101 10 [1,3,0,7,0,8,5,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step127231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127232⟩, True.intro⟩, step127233⟩, True.intro⟩, True.intro⟩, step127234⟩, True.intro⟩, step127235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32682 : Forces 13 101 9 [1,3,0,7,0,8,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step69949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69950⟩, True.intro⟩, step69951⟩, True.intro⟩, True.intro⟩, step69952⟩, True.intro⟩, step69953⟩, step69954⟩, True.intro⟩
  decide +kernel

theorem step69955 : Forces 13 101 10 [1,3,0,7,0,0,5,8,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step69956 : Forces 13 101 10 [1,3,9,7,0,0,5,8,6,0,0,2] [] Required := by
  refine collision 1 4 6 9 19 ?_
  decide +kernel

theorem step69957 : Forces 13 101 10 [1,3,0,7,9,0,5,8,6,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step69958 : Forces 13 101 10 [1,3,0,7,0,9,5,8,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step69959 : Forces 13 101 10 [1,3,0,7,0,0,5,8,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step127236 : Forces 13 101 11 [1,3,0,7,0,0,5,8,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step127237 : Forces 13 101 11 [1,3,10,7,0,0,5,8,6,0,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step127238 : Forces 13 101 11 [1,3,0,7,10,0,5,8,6,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step291923 : Forces 13 101 13 [1,3,0,7,0,10,5,8,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step291924 : Forces 13 101 13 [1,3,12,7,0,10,5,8,6,0,9,2] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step291925 : Forces 13 101 13 [1,3,0,7,12,10,5,8,6,0,9,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step291926 : Forces 13 101 13 [1,3,0,7,0,10,5,8,6,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step201349 : Forces 13 101 12 [1,3,0,7,0,10,5,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step291923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291924⟩, True.intro⟩, step291925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127239 : Forces 13 101 11 [1,3,0,7,0,10,5,8,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step201349
  decide +kernel

theorem step127240 : Forces 13 101 11 [1,3,0,7,0,0,5,8,6,10,9,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step69960 : Forces 13 101 10 [1,3,0,7,0,0,5,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step127236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127237⟩, True.intro⟩, step127238⟩, step127239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32683 : Forces 13 101 9 [1,3,0,7,0,0,5,8,6,0,0,2] [] Required := by
  refine splitGap ?_ step69955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69956⟩, True.intro⟩, step69957⟩, step69958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69959⟩, step69960⟩, True.intro⟩
  decide +kernel

theorem step69961 : Forces 13 101 10 [1,3,0,7,0,0,5,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step69962 : Forces 13 101 10 [1,3,9,7,0,0,5,0,6,8,0,2] [] Required := by
  refine priced 5001 [(278,p 0x3262d431692a520e54f1ca40a51852882942),(833,p 0x3262d44c841c79a2948)] ?_
  decide +kernel

theorem step127241 : Forces 13 101 11 [1,3,0,7,9,0,5,0,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step127242 : Forces 13 101 11 [1,3,10,7,9,0,5,0,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step201350 : Forces 13 101 12 [1,3,0,7,9,10,5,0,6,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step201351 : Forces 13 101 12 [1,3,11,7,9,10,5,0,6,8,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step201352 : Forces 13 101 12 [1,3,0,7,9,10,5,11,6,8,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step201353 : Forces 13 101 12 [1,3,0,7,9,10,5,0,6,8,11,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step127243 : Forces 13 101 11 [1,3,0,7,9,10,5,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step201350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201352⟩, True.intro⟩, True.intro⟩, step201353⟩, True.intro⟩
  decide +kernel

theorem step127244 : Forces 13 101 11 [1,3,0,7,9,0,5,10,6,8,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step201354 : Forces 13 101 12 [1,3,0,7,9,0,5,0,6,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201355 : Forces 13 101 12 [1,3,11,7,9,0,5,0,6,8,10,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step201356 : Forces 13 101 12 [1,3,0,7,9,11,5,0,6,8,10,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step201357 : Forces 13 101 12 [1,3,0,7,9,0,5,11,6,8,10,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step127245 : Forces 13 101 11 [1,3,0,7,9,0,5,0,6,8,10,2] [] Required := by
  refine splitGap ?_ step201354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201355⟩, True.intro⟩, True.intro⟩, step201356⟩, True.intro⟩, step201357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69963 : Forces 13 101 10 [1,3,0,7,9,0,5,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step127241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127242⟩, True.intro⟩, True.intro⟩, step127243⟩, True.intro⟩, step127244⟩, True.intro⟩, True.intro⟩, step127245⟩, True.intro⟩
  decide +kernel

theorem step69964 : Forces 13 101 10 [1,3,0,7,0,9,5,0,6,8,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step69965 : Forces 13 101 10 [1,3,0,7,0,0,5,9,6,8,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step127246 : Forces 13 101 11 [1,3,0,7,0,0,5,0,6,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step127247 : Forces 13 101 11 [1,3,10,7,0,0,5,0,6,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step127248 : Forces 13 101 11 [1,3,0,7,10,0,5,0,6,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step291927 : Forces 13 101 13 [1,3,0,7,0,10,5,0,6,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step291928 : Forces 13 101 13 [1,3,12,7,0,10,5,0,6,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step291929 : Forces 13 101 13 [1,3,0,7,12,10,5,0,6,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step291930 : Forces 13 101 13 [1,3,0,7,0,10,5,12,6,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step201358 : Forces 13 101 12 [1,3,0,7,0,10,5,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step291927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291928⟩, True.intro⟩, step291929⟩, True.intro⟩, True.intro⟩, step291930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127249 : Forces 13 101 11 [1,3,0,7,0,10,5,0,6,8,9,2] [] Required := by
  refine advance 10 12 ?_ step201358
  decide +kernel

theorem step127250 : Forces 13 101 11 [1,3,0,7,0,0,5,10,6,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step69966 : Forces 13 101 10 [1,3,0,7,0,0,5,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step127246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127247⟩, True.intro⟩, step127248⟩, step127249⟩, True.intro⟩, step127250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32684 : Forces 13 101 9 [1,3,0,7,0,0,5,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step69961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69962⟩, True.intro⟩, step69963⟩, step69964⟩, True.intro⟩, step69965⟩, True.intro⟩, True.intro⟩, step69966⟩, True.intro⟩
  decide +kernel

theorem step69967 : Forces 13 101 10 [1,3,0,7,0,0,5,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step69968 : Forces 13 101 10 [1,3,9,7,0,0,5,0,6,0,8,2] [] Required := by
  refine priced 10001 [(541,p 0x193149264a0e44f18a40a51852882942),(1621,p 0x3252924c941c79a2948),(270,p 0x52944c841c79a2948)] ?_
  decide +kernel

theorem step201359 : Forces 13 101 12 [1,3,0,7,9,0,5,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201360 : Forces 13 101 12 [1,3,11,7,9,0,5,0,6,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step201361 : Forces 13 101 12 [1,3,0,7,9,11,5,0,6,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step201362 : Forces 13 101 12 [1,3,0,7,9,0,5,11,6,0,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step291931 : Forces 13 101 13 [1,3,0,7,9,0,5,0,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291932 : Forces 13 101 13 [1,3,12,7,9,0,5,0,6,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step291933 : Forces 13 101 13 [1,3,0,7,9,12,5,0,6,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step291934 : Forces 13 101 13 [1,3,0,7,9,0,5,12,6,11,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step201363 : Forces 13 101 12 [1,3,0,7,9,0,5,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step291931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291932⟩, True.intro⟩, True.intro⟩, step291933⟩, True.intro⟩, step291934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127251 : Forces 13 101 11 [1,3,0,7,9,0,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step201359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201360⟩, True.intro⟩, True.intro⟩, step201361⟩, True.intro⟩, step201362⟩, True.intro⟩, step201363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69969 : Forces 13 101 10 [1,3,0,7,9,0,5,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127251
  decide +kernel

theorem step201364 : Forces 13 101 12 [1,3,0,7,0,9,5,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step201365 : Forces 13 101 12 [1,3,11,7,0,9,5,0,6,0,8,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step291935 : Forces 13 101 13 [1,3,0,7,11,9,5,0,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291936 : Forces 13 101 13 [1,3,12,7,11,9,5,0,6,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step291937 : Forces 13 101 13 [1,3,0,7,11,9,5,12,6,0,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step291938 : Forces 13 101 13 [1,3,0,7,11,9,5,0,6,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step201366 : Forces 13 101 12 [1,3,0,7,11,9,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step291935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291937⟩, True.intro⟩, step291938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291939 : Forces 13 101 13 [1,3,0,7,0,9,5,11,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step291940 : Forces 13 101 13 [1,3,12,7,0,9,5,11,6,0,8,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step370798 : Forces 13 101 14 [1,3,0,7,12,9,5,11,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step370799 : Forces 13 101 14 [1,3,13,7,12,9,5,11,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step370800 : Forces 13 101 14 [1,3,0,7,12,9,5,11,6,13,8,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step291941 : Forces 13 101 13 [1,3,0,7,12,9,5,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step370798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291942 : Forces 13 101 13 [1,3,0,7,0,9,5,11,6,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step201367 : Forces 13 101 12 [1,3,0,7,0,9,5,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step291939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291940⟩, True.intro⟩, step291941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291943 : Forces 13 101 13 [1,3,0,7,0,9,5,0,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step291944 : Forces 13 101 13 [1,3,12,7,0,9,5,0,6,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step291945 : Forces 13 101 13 [1,3,0,7,12,9,5,0,6,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step291946 : Forces 13 101 13 [1,3,0,7,0,9,5,12,6,11,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step201368 : Forces 13 101 12 [1,3,0,7,0,9,5,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step291943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291944⟩, True.intro⟩, step291945⟩, True.intro⟩, True.intro⟩, step291946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127252 : Forces 13 101 11 [1,3,0,7,0,9,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step201364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201365⟩, True.intro⟩, step201366⟩, True.intro⟩, True.intro⟩, step201367⟩, True.intro⟩, step201368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69970 : Forces 13 101 10 [1,3,0,7,0,9,5,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127252
  decide +kernel

theorem step201369 : Forces 13 101 12 [1,3,0,7,0,0,5,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step201370 : Forces 13 101 12 [1,3,11,7,0,0,5,9,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step291947 : Forces 13 101 13 [1,3,0,7,11,0,5,9,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291948 : Forces 13 101 13 [1,3,12,7,11,0,5,9,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step370801 : Forces 13 101 14 [1,3,0,7,11,12,5,9,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step370802 : Forces 13 101 14 [1,3,13,7,11,12,5,9,6,0,8,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step370803 : Forces 13 101 14 [1,3,0,7,11,12,5,9,6,13,8,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step291949 : Forces 13 101 13 [1,3,0,7,11,12,5,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step370801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291950 : Forces 13 101 13 [1,3,0,7,11,0,5,9,6,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step201371 : Forces 13 101 12 [1,3,0,7,11,0,5,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step291947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291948⟩, True.intro⟩, True.intro⟩, step291949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291951 : Forces 13 101 13 [1,3,0,7,0,11,5,9,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step291952 : Forces 13 101 13 [1,3,12,7,0,11,5,9,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step370804 : Forces 13 101 14 [1,3,0,7,12,11,5,9,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step370805 : Forces 13 101 14 [1,3,13,7,12,11,5,9,6,0,8,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step370806 : Forces 13 101 14 [1,3,0,7,12,11,5,9,6,13,8,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step291953 : Forces 13 101 13 [1,3,0,7,12,11,5,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step370804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291954 : Forces 13 101 13 [1,3,0,7,0,11,5,9,6,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step201372 : Forces 13 101 12 [1,3,0,7,0,11,5,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step291951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291952⟩, True.intro⟩, step291953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201373 : Forces 13 101 12 [1,3,0,7,0,0,5,9,6,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step127253 : Forces 13 101 11 [1,3,0,7,0,0,5,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step201369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201370⟩, True.intro⟩, step201371⟩, step201372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69971 : Forces 13 101 10 [1,3,0,7,0,0,5,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127253
  decide +kernel

theorem step201374 : Forces 13 101 12 [1,3,0,7,0,0,5,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step201375 : Forces 13 101 12 [1,3,11,7,0,0,5,0,6,9,8,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step291955 : Forces 13 101 13 [1,3,0,7,11,0,5,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291956 : Forces 13 101 13 [1,3,12,7,11,0,5,0,6,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step291957 : Forces 13 101 13 [1,3,0,7,11,12,5,0,6,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step291958 : Forces 13 101 13 [1,3,0,7,11,0,5,12,6,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step201376 : Forces 13 101 12 [1,3,0,7,11,0,5,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step291955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291956⟩, True.intro⟩, True.intro⟩, step291957⟩, True.intro⟩, step291958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291959 : Forces 13 101 13 [1,3,0,7,0,11,5,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step291960 : Forces 13 101 13 [1,3,12,7,0,11,5,0,6,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step291961 : Forces 13 101 13 [1,3,0,7,12,11,5,0,6,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step291962 : Forces 13 101 13 [1,3,0,7,0,11,5,12,6,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step201377 : Forces 13 101 12 [1,3,0,7,0,11,5,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step291959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291960⟩, True.intro⟩, step291961⟩, True.intro⟩, True.intro⟩, step291962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201378 : Forces 13 101 12 [1,3,0,7,0,0,5,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step127254 : Forces 13 101 11 [1,3,0,7,0,0,5,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step201374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201375⟩, True.intro⟩, step201376⟩, step201377⟩, True.intro⟩, step201378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69972 : Forces 13 101 10 [1,3,0,7,0,0,5,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step127254
  decide +kernel

theorem step32685 : Forces 13 101 9 [1,3,0,7,0,0,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step69967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69968⟩, True.intro⟩, step69969⟩, step69970⟩, True.intro⟩, step69971⟩, True.intro⟩, step69972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14549 : Forces 13 101 8 [1,3,0,7,0,0,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step32679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32680⟩, True.intro⟩, step32681⟩, step32682⟩, True.intro⟩, step32683⟩, True.intro⟩, step32684⟩, step32685⟩, True.intro⟩
  decide +kernel

end Pure13L101
