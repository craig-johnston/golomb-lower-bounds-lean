import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4493 : Forces 13 101 7 [1,0,2,0,0,0,4,0,5,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f1483162882),(1,p 0x1964c52499283913cd1083122082),(1,p 0x19314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step4494 : Forces 13 101 7 [1,6,2,0,0,0,4,0,5,0,0,3] [] Required := by
  refine priced 9999 [(370,p 0xcb2629254a41c9a268a41852082902),(1111,p 0xcb25a924c941c89e58a41842082102),(1112,p 0x32529421081a294a)] ?_
  decide +kernel

theorem step4495 : Forces 13 101 7 [1,0,2,6,0,0,4,0,5,0,0,3] [] Required := by
  refine priced 10000 [(300,p 0xcb2629264b41c9a639481ca31a2882),(773,p 0xcb262924c941c99e294814a3122082),(215,p 0xcb262924c941c79e294814a3122082),(85,p 0x1964c524992838f1ca50e1882),(258,p 0x19294a10840d14a50e1882),(343,p 0xb5ac294a)] ?_
  decide +kernel

theorem step11226 : Forces 13 101 8 [1,0,2,0,6,0,4,0,5,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step11227 : Forces 13 101 8 [1,7,2,0,6,0,4,0,5,0,0,3] [] Required := by
  refine priced 9 [(1,p 0x65931492a520e4c831468a41852082902),(1,p 0x64a528318c),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step11228 : Forces 13 101 8 [1,0,2,7,6,0,4,0,5,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x32c98a499250726418a1cc4162882),(1,p 0x32c98a493250722398a18c4122082),(1,p 0x64c528990838f18c50e1882)] ?_
  decide +kernel

theorem step11229 : Forces 13 101 8 [1,0,2,0,6,7,4,0,5,0,0,3] [] Required := by
  refine priced 10000 [(500,p 0x659314932620e290614828f1c831e3882),(333,p 0x32c98a493250710830d1083122082),(334,p 0xcae529221080e1882)] ?_
  decide +kernel

theorem step11230 : Forces 13 101 8 [1,0,2,0,6,0,4,7,5,0,0,3] [] Required := by
  refine priced 10000 [(42,p 0x659314918a40c51cb94628f1c83162882),(127,p 0x659314918a40c51c992628f1c83162882),(541,p 0x659314918a40a51c992628f1c83162882),(42,p 0x659314918a40a51c992628f1883162882),(127,p 0x659314918a40a51c990628b1483162882),(742,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step11231 : Forces 13 101 8 [1,0,2,0,6,0,4,0,5,7,0,3] [] Required := by
  refine priced 9998 [(333,p 0x64c5a862d264c41ca94628f1c831a3082),(223,p 0x64c5a862d254941c78e628b1483162882),(888,p 0x64c5a862d24c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step24917 : Forces 13 101 9 [1,0,2,0,6,0,4,0,5,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step24918 : Forces 13 101 9 [1,8,2,0,6,0,4,0,5,0,7,3] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step24919 : Forces 13 101 9 [1,0,2,8,6,0,4,0,5,0,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step24920 : Forces 13 101 9 [1,0,2,0,6,8,4,0,5,0,7,3] [] Required := by
  refine priced 10004 [(370,p 0x19314932620e290612828f1c831a3082),(186,p 0x19314932520e250612828f1c831a3082),(555,p 0x64c524992838b14830e1882),(556,p 0xe1882)] ?_
  decide +kernel

theorem step24921 : Forces 13 101 9 [1,0,2,0,6,0,4,8,5,0,7,3] [] Required := by
  refine priced 10000 [(263,p 0x19314918a40c51ca92628f1883162882),(526,p 0x19314918a40b51c990628d1883162882),(395,p 0xb52888c628910830e1882),(527,p 0xc630910830e1882)] ?_
  decide +kernel

theorem step24922 : Forces 13 101 9 [1,0,2,0,6,0,4,0,5,8,7,3] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step11232 : Forces 13 101 8 [1,0,2,0,6,0,4,0,5,0,7,3] [] Required := by
  refine splitGap ?_ step24917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24918⟩, True.intro⟩, step24919⟩, True.intro⟩, step24920⟩, True.intro⟩, step24921⟩, True.intro⟩, step24922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4496 : Forces 13 101 7 [1,0,2,0,6,0,4,0,5,0,0,3] [] Required := by
  refine splitGap ?_ step11226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11227⟩, True.intro⟩, step11228⟩, True.intro⟩, step11229⟩, True.intro⟩, step11230⟩, True.intro⟩, step11231⟩, step11232⟩, True.intro⟩
  decide +kernel

theorem step4497 : Forces 13 101 7 [1,0,2,0,0,6,4,0,5,0,0,3] [] Required := by
  refine priced 10004 [(227,p 0xcb2629264c41c520c4cf1c831e3882),(959,p 0xcb262924c941c4a0c3cb1483122082),(92,p 0xcb262924c941c420c3cb10830e1882),(21,p 0xcb25a924c941c420c3cb10830e1882),(93,p 0x6592d4926420e3cb10830e1882),(175,p 0x3252941ca50e1882)] ?_
  decide +kernel

theorem step4498 : Forces 13 101 7 [1,0,2,0,0,0,4,6,5,0,0,3] [] Required := by
  refine priced 10000 [(300,p 0xcb26292314816a3934cf1c831a2882),(773,p 0x32c98a4933cb1483122082),(215,p 0x32c98a48f3cb1483122082),(85,p 0x32c98a48f3c910830e1882),(258,p 0xc94a50d14a50e1882),(343,p 0xb5ac294a)] ?_
  decide +kernel

theorem step4499 : Forces 13 101 7 [1,0,2,0,0,0,4,0,5,6,0,3] [] Required := by
  refine priced 10000 [(86,p 0xc98b50c5a4c98839554f1c831e3882),(517,p 0xc98b50c5a4a9483913cd1483122082),(345,p 0xc98b50c5a499283913cd1083122082),(518,p 0xc98b50c5a499283913cb1083122082),(172,p 0xc98b50b5a4992838f3c910830e1882)] ?_
  decide +kernel

theorem step11233 : Forces 13 101 8 [1,0,2,0,0,0,4,0,5,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step11234 : Forces 13 101 8 [1,7,2,0,0,0,4,0,5,0,6,3] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step11235 : Forces 13 101 8 [1,0,2,7,0,0,4,0,5,0,6,3] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step24923 : Forces 13 101 9 [1,0,2,0,7,0,4,0,5,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step24924 : Forces 13 101 9 [1,8,2,0,7,0,4,0,5,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step24925 : Forces 13 101 9 [1,0,2,8,7,0,4,0,5,0,6,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step24926 : Forces 13 101 9 [1,0,2,0,7,8,4,0,5,0,6,3] [] Required := by
  refine priced 10004 [(667,p 0x1931492e520e250612828f1c83162882),(222,p 0xc98a493250710830b14830e1882),(167,p 0x64c524992838b14830e1882),(222,p 0x64b524992838910830e1882),(555,p 0x294a0e1882)] ?_
  decide +kernel

theorem step24927 : Forces 13 101 9 [1,0,2,0,7,0,4,8,5,0,6,3] [] Required := by
  refine priced 10000 [(263,p 0x19314918a40c51ca92628f1883162882),(526,p 0x19314918a40b51c990628d1883162882),(395,p 0xb52888c628910830e1882),(527,p 0xc630910830e1882)] ?_
  decide +kernel

theorem step24928 : Forces 13 101 9 [1,0,2,0,7,0,4,0,5,8,6,3] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step11236 : Forces 13 101 8 [1,0,2,0,7,0,4,0,5,0,6,3] [] Required := by
  refine splitGap ?_ step24923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24924⟩, True.intro⟩, step24925⟩, True.intro⟩, step24926⟩, True.intro⟩, step24927⟩, True.intro⟩, step24928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11237 : Forces 13 101 8 [1,0,2,0,0,7,4,0,5,0,6,3] [] Required := by
  refine priced 9999 [(317,p 0x3262925ca41c4a0c4cf1c83162882),(556,p 0x3262924c941c4a0c3cb1483122082),(317,p 0x3262924c941c420c3cb1483122082),(318,p 0x3262924c941c420c3cb10830e1882),(238,p 0x14a50e1882)] ?_
  decide +kernel

theorem step11238 : Forces 13 101 8 [1,0,2,0,0,0,4,7,5,0,6,3] [] Required := by
  refine priced 10005 [(560,p 0x326292314818a3954cf1c83162882),(224,p 0x326292314816a39344b1483162882),(261,p 0x14a5112c910830e1882),(186,p 0xf2c910830e1882),(299,p 0x2c910830e1882),(186,p 0x14a50e1882)] ?_
  decide +kernel

theorem step11239 : Forces 13 101 8 [1,0,2,0,0,0,4,0,5,7,6,3] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step4500 : Forces 13 101 7 [1,0,2,0,0,0,4,0,5,0,6,3] [] Required := by
  refine splitGap ?_ step11233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11234⟩, True.intro⟩, step11235⟩, step11236⟩, step11237⟩, True.intro⟩, step11238⟩, True.intro⟩, step11239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1581 : Forces 13 101 6 [1,0,2,0,0,0,4,0,5,0,0,3] [] Required := by
  refine splitGap ?_ step4493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4494⟩, True.intro⟩, step4495⟩, step4496⟩, step4497⟩, True.intro⟩, step4498⟩, True.intro⟩, step4499⟩, step4500⟩, True.intro⟩
  decide +kernel

theorem step1582 : Forces 13 101 6 [1,0,2,0,0,0,4,0,0,5,0,3] [] Required := by
  refine priced 9999 [(323,p 0x19316a32c96839344f1c83162882),(322,p 0x19316a32b94839144d1883162882),(161,p 0x19316a32a94839144b1483122082),(968,p 0x19316a2a890838f34910830e1882)] ?_
  decide +kernel

theorem step4501 : Forces 13 101 7 [1,0,2,0,0,0,4,0,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f1483162882),(1,p 0xcb299283913cd1083122082),(1,p 0x329a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step4502 : Forces 13 101 7 [1,6,2,0,0,0,4,0,0,0,5,3] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

theorem step4503 : Forces 13 101 7 [1,0,2,6,0,0,4,0,0,0,5,3] [] Required := by
  refine collision 2 4 10 12 8 ?_
  decide +kernel

theorem step11240 : Forces 13 101 8 [1,0,2,0,6,0,4,0,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step11241 : Forces 13 101 8 [1,7,2,0,6,0,4,0,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11242 : Forces 13 101 8 [1,0,2,7,6,0,4,0,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step11243 : Forces 13 101 8 [1,0,2,0,6,7,4,0,0,0,5,3] [] Required := by
  refine priced 10002 [(417,p 0x32caa4a0e250612828f1c83162882),(1041,p 0x195d3250710830b14830e1882),(417,p 0xcaa890838910830e1882),(208,p 0x55321080e1882)] ?_
  decide +kernel

theorem step55301 : Forces 13 101 10 [1,0,2,0,6,0,4,7,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step55302 : Forces 13 101 10 [1,9,2,0,6,0,4,7,0,0,5,3] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step55303 : Forces 13 101 10 [1,0,2,9,6,0,4,7,0,0,5,3] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step55304 : Forces 13 101 10 [1,0,2,0,6,9,4,7,0,0,5,3] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e252612928f1c83162882),(1,p 0x653252812938b14830e1882),(2,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step55305 : Forces 13 101 10 [1,0,2,0,6,0,4,7,9,0,5,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step107168 : Forces 13 101 11 [1,0,2,0,6,0,4,7,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step107169 : Forces 13 101 11 [1,10,2,0,6,0,4,7,0,9,5,3] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step107170 : Forces 13 101 11 [1,0,2,10,6,0,4,7,0,9,5,3] [] Required := by
  refine priced 10000 [(48,p 0x64c4a05a4e549314418820c31a3082),(104,p 0x64c4a05a4e54931439881cc31a3082),(48,p 0x64c4a05a4e54831439881cc31a3082),(19,p 0x64c4a05a4e44831439881cc3162882),(200,p 0x64c4a05a4e448314318818c3162882),(200,p 0x64c4a0524e448314318818c3162882),(19,p 0x64b4a0524e448314318818c3162882),(19,p 0x192d2822398a18c4162882),(57,p 0xc9694111cc5122082),(38,p 0xc9494111cc5122082),(19,p 0xa94941118c5122082),(915,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step107171 : Forces 13 101 11 [1,0,2,0,6,10,4,7,0,9,5,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step107172 : Forces 13 101 11 [1,0,2,0,6,0,4,7,10,9,5,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step55306 : Forces 13 101 10 [1,0,2,0,6,0,4,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step107168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107169⟩, True.intro⟩, step107170⟩, True.intro⟩, step107171⟩, True.intro⟩, True.intro⟩, step107172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24929 : Forces 13 101 9 [1,0,2,0,6,0,4,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step55301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55302⟩, True.intro⟩, step55303⟩, True.intro⟩, step55304⟩, True.intro⟩, True.intro⟩, step55305⟩, step55306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11244 : Forces 13 101 8 [1,0,2,0,6,0,4,7,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24929
  decide +kernel

theorem step55307 : Forces 13 101 10 [1,0,2,0,6,0,4,0,7,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step352930 : Forces 13 101 14 [1,9,2,0,6,0,4,0,7,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step352931 : Forces 13 101 14 [1,9,2,13,6,0,4,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step405820 : Forces 13 101 15 [1,9,2,0,6,13,4,0,7,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step405821 : Forces 13 101 15 [1,9,2,14,6,13,4,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step432890 : Forces 13 101 16 [1,9,2,0,6,13,4,14,7,0,5,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432891 : Forces 13 101 16 [1,9,2,15,6,13,4,14,7,0,5,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step432892 : Forces 13 101 16 [1,9,2,0,6,13,4,14,7,15,5,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step405822 : Forces 13 101 15 [1,9,2,0,6,13,4,14,7,0,5,3] [] Required := by
  refine splitGap ?_ step432890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405823 : Forces 13 101 15 [1,9,2,0,6,13,4,0,7,14,5,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step352932 : Forces 13 101 14 [1,9,2,0,6,13,4,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step405820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405822⟩, True.intro⟩, step405823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405824 : Forces 13 101 15 [1,9,2,0,6,0,4,13,7,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step405825 : Forces 13 101 15 [1,9,2,14,6,0,4,13,7,0,5,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step405826 : Forces 13 101 15 [1,9,2,0,6,14,4,13,7,0,5,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step405827 : Forces 13 101 15 [1,9,2,0,6,0,4,13,7,14,5,3] [] Required := by
  refine priced 10 [(1,p 0x44731458a41842082102),(1,p 0x111cc5162906)] ?_
  decide +kernel

theorem step352933 : Forces 13 101 14 [1,9,2,0,6,0,4,13,7,0,5,3] [] Required := by
  refine splitGap ?_ step405824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405825⟩, True.intro⟩, step405826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352934 : Forces 13 101 14 [1,9,2,0,6,0,4,0,7,13,5,3] [] Required := by
  refine priced 10 [(1,p 0x264a0e44731458a41842082102),(1,p 0x99283911cc5162906)] ?_
  decide +kernel

theorem step261929 : Forces 13 101 13 [1,9,2,0,6,0,4,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step352930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step352931⟩, True.intro⟩, step352932⟩, True.intro⟩, step352933⟩, True.intro⟩, step352934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173661 : Forces 13 101 12 [1,9,2,0,6,0,4,0,7,0,5,3] [] Required := by
  refine advance 0 3 ?_ step261929
  decide +kernel

theorem step107173 : Forces 13 101 11 [1,9,2,0,6,0,4,0,7,0,5,3] [] Required := by
  refine advance 1 3 ?_ step173661
  decide +kernel

theorem step55308 : Forces 13 101 10 [1,9,2,0,6,0,4,0,7,0,5,3] [] Required := by
  refine advance 0 2 ?_ step107173
  decide +kernel

theorem step55309 : Forces 13 101 10 [1,0,2,9,6,0,4,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step107174 : Forces 13 101 11 [1,0,2,0,6,9,4,0,7,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107175 : Forces 13 101 11 [1,10,2,0,6,9,4,0,7,0,5,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step107176 : Forces 13 101 11 [1,0,2,10,6,9,4,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107177 : Forces 13 101 11 [1,0,2,0,6,9,4,10,7,0,5,3] [] Required := by
  refine priced 10002 [(411,p 0x326292314814a38d1883162882),(222,p 0x19314918a40d1883162882),(126,p 0x19314916a40d1483162882),(159,p 0x192d4914a40b1483162882),(633,p 0x18a50910830e1882),(31,p 0x294a0e1882)] ?_
  decide +kernel

theorem step107178 : Forces 13 101 11 [1,0,2,0,6,9,4,0,7,10,5,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step55310 : Forces 13 101 10 [1,0,2,0,6,9,4,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step107174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107175⟩, True.intro⟩, step107176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107177⟩, True.intro⟩, step107178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55311 : Forces 13 101 10 [1,0,2,0,6,0,4,9,7,0,5,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55312 : Forces 13 101 10 [1,0,2,0,6,0,4,0,7,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step24930 : Forces 13 101 9 [1,0,2,0,6,0,4,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step55307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55308⟩, True.intro⟩, step55309⟩, True.intro⟩, step55310⟩, True.intro⟩, step55311⟩, True.intro⟩, step55312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11245 : Forces 13 101 8 [1,0,2,0,6,0,4,0,7,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24930
  decide +kernel

theorem step55313 : Forces 13 101 10 [1,0,2,0,6,0,4,0,0,7,5,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step55314 : Forces 13 101 10 [1,9,2,0,6,0,4,0,0,7,5,3] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step55315 : Forces 13 101 10 [1,0,2,9,6,0,4,0,0,7,5,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step55316 : Forces 13 101 10 [1,0,2,0,6,9,4,0,0,7,5,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step107179 : Forces 13 101 11 [1,0,2,0,6,0,4,9,0,7,5,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step107180 : Forces 13 101 11 [1,10,2,0,6,0,4,9,0,7,5,3] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step107181 : Forces 13 101 11 [1,0,2,10,6,0,4,9,0,7,5,3] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step107182 : Forces 13 101 11 [1,0,2,0,6,10,4,9,0,7,5,3] [] Required := by
  refine priced 10 [(1,p 0x19252812938b1483122082),(1,p 0x15252812938b14830e1882)] ?_
  decide +kernel

theorem step107183 : Forces 13 101 11 [1,0,2,0,6,0,4,9,10,7,5,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step55317 : Forces 13 101 10 [1,0,2,0,6,0,4,9,0,7,5,3] [] Required := by
  refine splitGap ?_ step107179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107180⟩, True.intro⟩, step107181⟩, True.intro⟩, step107182⟩, True.intro⟩, True.intro⟩, step107183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55318 : Forces 13 101 10 [1,0,2,0,6,0,4,0,9,7,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step24931 : Forces 13 101 9 [1,0,2,0,6,0,4,0,0,7,5,3] [] Required := by
  refine splitGap ?_ step55313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55314⟩, True.intro⟩, step55315⟩, True.intro⟩, step55316⟩, True.intro⟩, step55317⟩, step55318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11246 : Forces 13 101 8 [1,0,2,0,6,0,4,0,0,7,5,3] [] Required := by
  refine advance 10 12 ?_ step24931
  decide +kernel

theorem step4504 : Forces 13 101 7 [1,0,2,0,6,0,4,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step11240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11241⟩, True.intro⟩, step11242⟩, True.intro⟩, step11243⟩, True.intro⟩, step11244⟩, step11245⟩, step11246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11247 : Forces 13 101 8 [1,0,2,0,0,6,4,0,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step11248 : Forces 13 101 8 [1,7,2,0,0,6,4,0,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11249 : Forces 13 101 8 [1,0,2,7,0,6,4,0,0,0,5,3] [] Required := by
  refine priced 10003 [(556,p 0x32caa4a0e25062239481ca3122082),(833,p 0x19653250710830f18a4122082),(278,p 0x6534c841c420c14a5122082),(139,p 0x2d4a22420e)] ?_
  decide +kernel

theorem step11250 : Forces 13 101 8 [1,0,2,0,7,6,4,0,0,0,5,3] [] Required := by
  refine priced 10002 [(417,p 0x32caa4a0e250612828f1c83162882),(1041,p 0x195d3250710830b14830e1882),(417,p 0xcaa890838910830e1882),(208,p 0x55321080e1882)] ?_
  decide +kernel

theorem step11251 : Forces 13 101 8 [1,0,2,0,0,6,4,7,0,0,5,3] [] Required := by
  refine priced 10006 [(417,p 0x32c98940c49c624c4d120831e3882),(333,p 0x32a92940949c4a4c3c910830e1882),(167,p 0x194c94a04a4e34910830e1882),(583,p 0x324a522c910830e1882),(167,p 0x2a4a522c910830e1882)] ?_
  decide +kernel

theorem step55319 : Forces 13 101 10 [1,0,2,0,0,6,4,0,7,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step55320 : Forces 13 101 10 [1,9,2,0,0,6,4,0,7,0,5,3] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step55321 : Forces 13 101 10 [1,0,2,9,0,6,4,0,7,0,5,3] [] Required := by
  refine priced 10002 [(111,p 0x19314932620e2d0626494824a31e3882),(222,p 0x193149264a0e25061e314818a3122082),(1000,p 0xc98a493250710830f18a4122082),(223,p 0xc96a493250710830f18a4122082)] ?_
  decide +kernel

theorem step55322 : Forces 13 101 10 [1,0,2,0,9,6,4,0,7,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x193149264a0e250610828d1883122082),(1,p 0x64a524990838910830e1882)] ?_
  decide +kernel

theorem step55323 : Forces 13 101 10 [1,0,2,0,0,6,4,9,7,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x3262923cb1483122082),(1,p 0x3252923cb14830e1882)] ?_
  decide +kernel

theorem step55324 : Forces 13 101 10 [1,0,2,0,0,6,4,0,7,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step24932 : Forces 13 101 9 [1,0,2,0,0,6,4,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step55319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55320⟩, True.intro⟩, step55321⟩, step55322⟩, True.intro⟩, True.intro⟩, step55323⟩, True.intro⟩, step55324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11252 : Forces 13 101 8 [1,0,2,0,0,6,4,0,7,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24932
  decide +kernel

theorem step11253 : Forces 13 101 8 [1,0,2,0,0,6,4,0,0,7,5,3] [] Required := by
  refine priced 20 [(1,p 0x195ca41c4a0c44f1c83122082),(1,p 0x194c941c420c3cb1483122082),(1,p 0x1544841c420c3c910830e1882),(1,p 0xaa2420e34910830e1882)] ?_
  decide +kernel

theorem step4505 : Forces 13 101 7 [1,0,2,0,0,6,4,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step11247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11248⟩, True.intro⟩, step11249⟩, step11250⟩, True.intro⟩, True.intro⟩, step11251⟩, step11252⟩, step11253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11254 : Forces 13 101 8 [1,0,2,0,0,0,4,6,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step11255 : Forces 13 101 8 [1,7,2,0,0,0,4,6,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11256 : Forces 13 101 8 [1,0,2,7,0,0,4,6,0,0,5,3] [] Required := by
  refine priced 10000 [(409,p 0x32c98940c49cba2414820a31a3082),(46,p 0x32a92940949c89a294814a3122082),(909,p 0x32a92940949c896294814a3122082),(45,p 0x6494a4896294814a30e1882)] ?_
  decide +kernel

theorem step55325 : Forces 13 101 10 [1,0,2,0,7,0,4,6,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step55326 : Forces 13 101 10 [1,9,2,0,7,0,4,6,0,0,5,3] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step55327 : Forces 13 101 10 [1,0,2,9,7,0,4,6,0,0,5,3] [] Required := by
  refine priced 10000 [(411,p 0x1964c4a0524e4c8314318818c3162882),(222,p 0x1964c4a04a4e4c8314318818c3162882),(126,p 0xcb25a50252722418a18c4162882),(159,p 0x657292812939120c5162882),(601,p 0x32992941118c50e1882),(32,p 0xca64a5018c60e1882),(31,p 0x2a4a5218c60e1882)] ?_
  decide +kernel

theorem step55328 : Forces 13 101 10 [1,0,2,0,7,9,4,6,0,0,5,3] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e252612928f1c83162882),(1,p 0x653252812938b14830e1882),(2,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step55329 : Forces 13 101 10 [1,0,2,0,7,0,4,6,9,0,5,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55330 : Forces 13 101 10 [1,0,2,0,7,0,4,6,0,9,5,3] [] Required := by
  refine priced 10001 [(179,p 0xc98940c49c990628f1c83162882),(357,p 0xc98940c49c990628f1883162882),(535,p 0xa92940949c88e628b14830e1882),(893,p 0x25290e630910830e1882)] ?_
  decide +kernel

theorem step24933 : Forces 13 101 9 [1,0,2,0,7,0,4,6,0,0,5,3] [] Required := by
  refine splitGap ?_ step55325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55326⟩, True.intro⟩, step55327⟩, True.intro⟩, step55328⟩, True.intro⟩, True.intro⟩, step55329⟩, step55330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11257 : Forces 13 101 8 [1,0,2,0,7,0,4,6,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24933
  decide +kernel

theorem step11258 : Forces 13 101 8 [1,0,2,0,0,7,4,6,0,0,5,3] [] Required := by
  refine priced 10006 [(417,p 0x32c98940c49c624c4d120831e3882),(333,p 0x32a92940949c4a4c3c910830e1882),(167,p 0x194c94a04a4e34910830e1882),(583,p 0x324a522c910830e1882),(167,p 0x2a4a522c910830e1882)] ?_
  decide +kernel

theorem step11259 : Forces 13 101 8 [1,0,2,0,0,0,4,6,7,0,5,3] [] Required := by
  refine priced 10005 [(560,p 0x326292314818a3954cf1c83162882),(224,p 0x326292314816a39344b1483162882),(261,p 0x14a5112c910830e1882),(186,p 0xf2c910830e1882),(299,p 0x2c910830e1882),(186,p 0x14a50e1882)] ?_
  decide +kernel

theorem step11260 : Forces 13 101 8 [1,0,2,0,0,0,4,6,0,7,5,3] [] Required := by
  refine priced 10004 [(167,p 0x1931281893934512083162882),(1111,p 0x19292812939144b1483122082),(55,p 0x1294913c910830e1882),(445,p 0xf2c910830e1882),(389,p 0x294a)] ?_
  decide +kernel

theorem step4506 : Forces 13 101 7 [1,0,2,0,0,0,4,6,0,0,5,3] [] Required := by
  refine splitGap ?_ step11254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11255⟩, True.intro⟩, step11256⟩, step11257⟩, step11258⟩, True.intro⟩, True.intro⟩, step11259⟩, step11260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11261 : Forces 13 101 8 [1,0,2,0,0,0,4,0,6,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step11262 : Forces 13 101 8 [1,7,2,0,0,0,4,0,6,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11263 : Forces 13 101 8 [1,0,2,7,0,0,4,0,6,0,5,3] [] Required := by
  refine priced 10002 [(154,p 0x32629264c41c9a239481ca3162882),(231,p 0x32629254941c9a239481ca3162882),(384,p 0x32629254941c99e314814a3122082),(385,p 0x3262924c941c89e314814a3122082),(384,p 0x192949264a0e3cb14a4122082)] ?_
  decide +kernel

theorem step55331 : Forces 13 101 10 [1,0,2,0,7,0,4,0,6,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step55332 : Forces 13 101 10 [1,9,2,0,7,0,4,0,6,0,5,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e44731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step55333 : Forces 13 101 10 [1,0,2,9,7,0,4,0,6,0,5,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step107184 : Forces 13 101 11 [1,0,2,0,7,9,4,0,6,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107185 : Forces 13 101 11 [1,10,2,0,7,9,4,0,6,0,5,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step107186 : Forces 13 101 11 [1,0,2,10,7,9,4,0,6,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107187 : Forces 13 101 11 [1,0,2,0,7,9,4,10,6,0,5,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step107188 : Forces 13 101 11 [1,0,2,0,7,9,4,0,6,10,5,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step55334 : Forces 13 101 10 [1,0,2,0,7,9,4,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step107184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107185⟩, True.intro⟩, step107186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107187⟩, True.intro⟩, step107188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55335 : Forces 13 101 10 [1,0,2,0,7,0,4,9,6,0,5,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55336 : Forces 13 101 10 [1,0,2,0,7,0,4,0,6,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step24934 : Forces 13 101 9 [1,0,2,0,7,0,4,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step55331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55332⟩, True.intro⟩, step55333⟩, True.intro⟩, step55334⟩, True.intro⟩, step55335⟩, True.intro⟩, step55336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11264 : Forces 13 101 8 [1,0,2,0,7,0,4,0,6,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24934
  decide +kernel

theorem step55337 : Forces 13 101 10 [1,0,2,0,0,7,4,0,6,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step55338 : Forces 13 101 10 [1,9,2,0,0,7,4,0,6,0,5,3] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step55339 : Forces 13 101 10 [1,0,2,9,0,7,4,0,6,0,5,3] [] Required := by
  refine collision 2 4 5 7 11 ?_
  decide +kernel

theorem step107189 : Forces 13 101 11 [1,0,2,0,9,7,4,0,6,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107190 : Forces 13 101 11 [1,10,2,0,9,7,4,0,6,0,5,3] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step107191 : Forces 13 101 11 [1,0,2,10,9,7,4,0,6,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107192 : Forces 13 101 11 [1,0,2,0,9,7,4,10,6,0,5,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step107193 : Forces 13 101 11 [1,0,2,0,9,7,4,0,6,10,5,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step55340 : Forces 13 101 10 [1,0,2,0,9,7,4,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step107189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107190⟩, True.intro⟩, step107191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107192⟩, True.intro⟩, step107193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55341 : Forces 13 101 10 [1,0,2,0,0,7,4,9,6,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x3262923cb1483122082),(1,p 0x3252923cb14830e1882)] ?_
  decide +kernel

theorem step55342 : Forces 13 101 10 [1,0,2,0,0,7,4,0,6,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step24935 : Forces 13 101 9 [1,0,2,0,0,7,4,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step55337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55338⟩, True.intro⟩, step55339⟩, step55340⟩, True.intro⟩, True.intro⟩, step55341⟩, True.intro⟩, step55342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11265 : Forces 13 101 8 [1,0,2,0,0,7,4,0,6,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24935
  decide +kernel

theorem step11266 : Forces 13 101 8 [1,0,2,0,0,0,4,7,6,0,5,3] [] Required := by
  refine priced 10005 [(560,p 0x326292314818a3954cf1c83162882),(224,p 0x326292314816a39344b1483162882),(261,p 0x14a5112c910830e1882),(186,p 0xf2c910830e1882),(299,p 0x2c910830e1882),(186,p 0x14a50e1882)] ?_
  decide +kernel

theorem step11267 : Forces 13 101 8 [1,0,2,0,0,0,4,0,6,7,5,3] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step4507 : Forces 13 101 7 [1,0,2,0,0,0,4,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step11261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11262⟩, True.intro⟩, step11263⟩, step11264⟩, step11265⟩, True.intro⟩, step11266⟩, True.intro⟩, step11267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4508 : Forces 13 101 7 [1,0,2,0,0,0,4,0,0,6,5,3] [] Required := by
  refine priced 10001 [(227,p 0x32c96839344f1c83162882),(455,p 0x32c96839144f1883162882),(1136,p 0x2a890838f34910830e1882)] ?_
  decide +kernel

theorem step1583 : Forces 13 101 6 [1,0,2,0,0,0,4,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step4501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4502⟩, True.intro⟩, step4503⟩, step4504⟩, step4505⟩, True.intro⟩, step4506⟩, step4507⟩, step4508⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
