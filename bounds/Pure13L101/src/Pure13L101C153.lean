import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10957 : Forces 13 101 8 [1,2,0,0,0,6,0,0,5,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10958 : Forces 13 101 8 [1,2,7,0,0,6,0,0,5,0,0,4] [] Required := by
  refine priced 10003 [(455,p 0xcb2629255324e61e68a41852082902),(909,p 0xcae52924d11ce61a48841842082102),(1818,p 0xcaa52924cf1ce61a2108),(454,p 0xc94a5111ce71a2108)] ?_
  decide +kernel

theorem step24153 : Forces 13 101 9 [1,2,0,7,0,6,0,0,5,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step24154 : Forces 13 101 9 [1,2,8,7,0,6,0,0,5,0,0,4] [] Required := by
  refine priced 10000 [(400,p 0x65931492aa92730f1ca40c51862882942),(133,p 0xcb2629255320e61e3148),(400,p 0xcb25a925511ce61a3148),(134,p 0xcb25a924d11ce61a3148),(733,p 0x3262944d11ce61a2948),(600,p 0xc94a513447398294a)] ?_
  decide +kernel

theorem step24155 : Forces 13 101 9 [1,2,0,7,8,6,0,0,5,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0x659314932a92730939441c834618830c2),(222,p 0x65931492a990730739439c82c518828c2),(444,p 0x5ca52839ce),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step24156 : Forces 13 101 9 [1,2,0,7,0,6,8,0,5,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24157 : Forces 13 101 9 [1,2,0,7,0,6,0,8,5,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x659314918a41728e626414834618830c2),(83,p 0x659314918a41524e622394834618830c2),(667,p 0x6592d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step24158 : Forces 13 101 9 [1,2,0,7,0,6,0,0,5,8,0,4] [] Required := by
  refine priced 10003 [(278,p 0x64c5a862d265728e626414834618830c2),(278,p 0x64c5a862d255320e61e394824418820c2),(833,p 0x64c5a862d255120e61e314824418820c2)] ?_
  decide +kernel

theorem step54132 : Forces 13 101 10 [1,2,0,7,0,6,0,0,5,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54133 : Forces 13 101 10 [1,2,9,7,0,6,0,0,5,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step105080 : Forces 13 101 11 [1,2,0,7,9,6,0,0,5,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step105081 : Forces 13 101 11 [1,2,10,7,9,6,0,0,5,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105082 : Forces 13 101 11 [1,2,0,7,9,6,10,0,5,0,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step105083 : Forces 13 101 11 [1,2,0,7,9,6,0,10,5,0,8,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step105084 : Forces 13 101 11 [1,2,0,7,9,6,0,0,5,10,8,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step54134 : Forces 13 101 10 [1,2,0,7,9,6,0,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step105080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105082⟩, step105083⟩, True.intro⟩, step105084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54135 : Forces 13 101 10 [1,2,0,7,0,6,9,0,5,0,8,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step54136 : Forces 13 101 10 [1,2,0,7,0,6,0,9,5,0,8,4] [] Required := by
  refine priced 10002 [(83,p 0x19314918a41728e626414834618830c2),(417,p 0x19314918a41524e622394834618830c2),(167,p 0x19314916a41324e61e314824418820c2),(500,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step54137 : Forces 13 101 10 [1,2,0,7,0,6,0,0,5,9,8,4] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step24159 : Forces 13 101 9 [1,2,0,7,0,6,0,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step54132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54133⟩, True.intro⟩, step54134⟩, True.intro⟩, step54135⟩, step54136⟩, True.intro⟩, step54137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10959 : Forces 13 101 8 [1,2,0,7,0,6,0,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step24153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24154⟩, True.intro⟩, step24155⟩, True.intro⟩, step24156⟩, step24157⟩, True.intro⟩, step24158⟩, step24159⟩, True.intro⟩
  decide +kernel

theorem step24160 : Forces 13 101 9 [1,2,0,0,7,6,0,0,5,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step24161 : Forces 13 101 9 [1,2,8,0,7,6,0,0,5,0,0,4] [] Required := by
  refine priced 10003 [(725,p 0x65931492ea92730939478c41862083102),(289,p 0x32b94a4933c73982908),(580,p 0x195ca52499e39cc),(290,p 0x65729492239ce)] ?_
  decide +kernel

theorem step24162 : Forces 13 101 9 [1,2,0,8,7,6,0,0,5,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0x659314932a92730939441c834618830c2),(222,p 0x65931492a990730739439c82c518828c2),(444,p 0x5ca52839ce),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step54138 : Forces 13 101 10 [1,2,0,0,7,6,8,0,5,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step54139 : Forces 13 101 10 [1,2,9,0,7,6,8,0,5,0,0,4] [] Required := by
  refine priced 9997 [(526,p 0x32c98a4992d0714830941478e41872083902),(527,p 0xcae52924c841c2108),(1052,p 0x32a94a4884202108)] ?_
  decide +kernel

theorem step54140 : Forces 13 101 10 [1,2,0,9,7,6,8,0,5,0,0,4] [] Required := by
  refine priced 4998 [(128,p 0x32c98a499310716830a4144a083c718838c2),(513,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step54141 : Forces 13 101 10 [1,2,0,0,7,6,8,9,5,0,0,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step54142 : Forces 13 101 10 [1,2,0,0,7,6,8,0,5,9,0,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step54143 : Forces 13 101 10 [1,2,0,0,7,6,8,0,5,0,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step24163 : Forces 13 101 9 [1,2,0,0,7,6,8,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step54138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54139⟩, step54140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54141⟩, True.intro⟩, step54142⟩, step54143⟩, True.intro⟩
  decide +kernel

theorem step24164 : Forces 13 101 9 [1,2,0,0,7,6,0,8,5,0,0,4] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step24165 : Forces 13 101 9 [1,2,0,0,7,6,0,0,5,8,0,4] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step54144 : Forces 13 101 10 [1,2,0,0,7,6,0,0,5,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step54145 : Forces 13 101 10 [1,2,9,0,7,6,0,0,5,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step105085 : Forces 13 101 11 [1,2,0,9,7,6,0,0,5,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step105086 : Forces 13 101 11 [1,2,10,9,7,6,0,0,5,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105087 : Forces 13 101 11 [1,2,0,9,7,6,10,0,5,0,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step105088 : Forces 13 101 11 [1,2,0,9,7,6,0,10,5,0,8,4] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520b94730939441c834618830c2),(416,p 0xc98a48c520a92730839439c834618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step105089 : Forces 13 101 11 [1,2,0,9,7,6,0,0,5,10,8,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step54146 : Forces 13 101 10 [1,2,0,9,7,6,0,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step105085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105087⟩, step105088⟩, True.intro⟩, step105089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105090 : Forces 13 101 11 [1,2,0,0,7,6,9,0,5,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step105091 : Forces 13 101 11 [1,2,10,0,7,6,9,0,5,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step170644 : Forces 13 101 12 [1,2,0,10,7,6,9,0,5,0,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step170645 : Forces 13 101 12 [1,2,11,10,7,6,9,0,5,0,8,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step170646 : Forces 13 101 12 [1,2,0,10,7,6,9,11,5,0,8,4] [] Required := by
  refine priced 41 [(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2),(1,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step170647 : Forces 13 101 12 [1,2,0,10,7,6,9,0,5,11,8,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step105092 : Forces 13 101 11 [1,2,0,10,7,6,9,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step170644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170646⟩, True.intro⟩, step170647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105093 : Forces 13 101 11 [1,2,0,0,7,6,9,10,5,0,8,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step105094 : Forces 13 101 11 [1,2,0,0,7,6,9,0,5,10,8,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step54147 : Forces 13 101 10 [1,2,0,0,7,6,9,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step105090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105091⟩, step105092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105093⟩, True.intro⟩, step105094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105095 : Forces 13 101 11 [1,2,0,0,7,6,0,9,5,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step105096 : Forces 13 101 11 [1,2,10,0,7,6,0,9,5,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105097 : Forces 13 101 11 [1,2,0,10,7,6,0,9,5,0,8,4] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520b94730939441c834618830c2),(416,p 0xc98a48c520a92730839439c834618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step105098 : Forces 13 101 11 [1,2,0,0,7,6,10,9,5,0,8,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step105099 : Forces 13 101 11 [1,2,0,0,7,6,0,9,5,10,8,4] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step54148 : Forces 13 101 10 [1,2,0,0,7,6,0,9,5,0,8,4] [] Required := by
  refine splitGap ?_ step105095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105096⟩, step105097⟩, True.intro⟩, True.intro⟩, step105098⟩, True.intro⟩, True.intro⟩, step105099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105100 : Forces 13 101 11 [1,2,0,0,7,6,0,0,5,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step105101 : Forces 13 101 11 [1,2,10,0,7,6,0,0,5,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105102 : Forces 13 101 11 [1,2,0,10,7,6,0,0,5,9,8,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step105103 : Forces 13 101 11 [1,2,0,0,7,6,10,0,5,9,8,4] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step105104 : Forces 13 101 11 [1,2,0,0,7,6,0,10,5,9,8,4] [] Required := by
  refine priced 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step54149 : Forces 13 101 10 [1,2,0,0,7,6,0,0,5,9,8,4] [] Required := by
  refine splitGap ?_ step105100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105101⟩, step105102⟩, True.intro⟩, True.intro⟩, step105103⟩, step105104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24166 : Forces 13 101 9 [1,2,0,0,7,6,0,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step54144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54145⟩, step54146⟩, True.intro⟩, True.intro⟩, step54147⟩, step54148⟩, True.intro⟩, step54149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10960 : Forces 13 101 8 [1,2,0,0,7,6,0,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step24160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24161⟩, step24162⟩, True.intro⟩, True.intro⟩, step24163⟩, step24164⟩, True.intro⟩, step24165⟩, step24166⟩, True.intro⟩
  decide +kernel

theorem step24167 : Forces 13 101 9 [1,2,0,0,0,6,7,0,5,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step24168 : Forces 13 101 9 [1,2,8,0,0,6,7,0,5,0,0,4] [] Required := by
  refine priced 9998 [(208,p 0x65931492e520e25062678c41862083102),(1250,p 0x6592d49264a0e21061e58841842082102),(209,p 0x32a94a49321071a2108),(625,p 0xcaa529221081a2108),(208,p 0x32529421081a2108)] ?_
  decide +kernel

theorem step24169 : Forces 13 101 9 [1,2,0,8,0,6,7,0,5,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step54150 : Forces 13 101 10 [1,2,0,0,8,6,7,0,5,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step54151 : Forces 13 101 10 [1,2,9,0,8,6,7,0,5,0,0,4] [] Required := by
  refine priced 9997 [(526,p 0x32c98a4992d0714830941478e41872083902),(527,p 0xcae52924c841c2108),(1052,p 0x32a94a4884202108)] ?_
  decide +kernel

theorem step54152 : Forces 13 101 10 [1,2,0,9,8,6,7,0,5,0,0,4] [] Required := by
  refine priced 4998 [(128,p 0x32c98a499310716830a4144a083c718838c2),(513,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step54153 : Forces 13 101 10 [1,2,0,0,8,6,7,9,5,0,0,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step54154 : Forces 13 101 10 [1,2,0,0,8,6,7,0,5,9,0,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step54155 : Forces 13 101 10 [1,2,0,0,8,6,7,0,5,0,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step24170 : Forces 13 101 9 [1,2,0,0,8,6,7,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step54150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54151⟩, step54152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54153⟩, True.intro⟩, step54154⟩, step54155⟩, True.intro⟩
  decide +kernel

theorem step24171 : Forces 13 101 9 [1,2,0,0,0,6,7,8,5,0,0,4] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step24172 : Forces 13 101 9 [1,2,0,0,0,6,7,0,5,8,0,4] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step54156 : Forces 13 101 10 [1,2,0,0,0,6,7,0,5,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step54157 : Forces 13 101 10 [1,2,9,0,0,6,7,0,5,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step54158 : Forces 13 101 10 [1,2,0,9,0,6,7,0,5,0,8,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step105105 : Forces 13 101 11 [1,2,0,0,9,6,7,0,5,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step105106 : Forces 13 101 11 [1,2,10,0,9,6,7,0,5,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step170648 : Forces 13 101 12 [1,2,0,10,9,6,7,0,5,0,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step170649 : Forces 13 101 12 [1,2,11,10,9,6,7,0,5,0,8,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step170650 : Forces 13 101 12 [1,2,0,10,9,6,7,11,5,0,8,4] [] Required := by
  refine priced 41 [(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2),(1,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step170651 : Forces 13 101 12 [1,2,0,10,9,6,7,0,5,11,8,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step105107 : Forces 13 101 11 [1,2,0,10,9,6,7,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step170648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170650⟩, True.intro⟩, step170651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105108 : Forces 13 101 11 [1,2,0,0,9,6,7,10,5,0,8,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step105109 : Forces 13 101 11 [1,2,0,0,9,6,7,0,5,10,8,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step54159 : Forces 13 101 10 [1,2,0,0,9,6,7,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step105105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105106⟩, step105107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105108⟩, True.intro⟩, step105109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54160 : Forces 13 101 10 [1,2,0,0,0,6,7,9,5,0,8,4] [] Required := by
  refine priced 33 [(3,p 0x64c524529044f24418820c2),(1,p 0x64c524529044d24418820c2),(1,p 0x3252923cb24418820c2),(1,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step54161 : Forces 13 101 10 [1,2,0,0,0,6,7,0,5,9,8,4] [] Required := by
  refine priced 10000 [(1333,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cb1c318818c2),(667,p 0x162108)] ?_
  decide +kernel

theorem step24173 : Forces 13 101 9 [1,2,0,0,0,6,7,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step54156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54157⟩, step54158⟩, step54159⟩, True.intro⟩, True.intro⟩, step54160⟩, True.intro⟩, step54161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10961 : Forces 13 101 8 [1,2,0,0,0,6,7,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step24167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24168⟩, step24169⟩, step24170⟩, True.intro⟩, True.intro⟩, step24171⟩, True.intro⟩, step24172⟩, step24173⟩, True.intro⟩
  decide +kernel

theorem step24174 : Forces 13 101 9 [1,2,0,0,0,6,0,7,5,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24175 : Forces 13 101 9 [1,2,8,0,0,6,0,7,5,0,0,4] [] Required := by
  refine priced 9998 [(476,p 0x659314918a41528e62678c41862083102),(476,p 0x6592d4914a41320e61a58841842082102),(1429,p 0x3252941ce7162108),(476,p 0xc94a50739c294a)] ?_
  decide +kernel

theorem step24176 : Forces 13 101 9 [1,2,0,8,0,6,0,7,5,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x659314918a41728e626414834618830c2),(83,p 0x659314918a41524e622394834618830c2),(667,p 0x6592d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step24177 : Forces 13 101 9 [1,2,0,0,8,6,0,7,5,0,0,4] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step24178 : Forces 13 101 9 [1,2,0,0,0,6,8,7,5,0,0,4] [] Required := by
  refine priced 10002 [(250,p 0x659314918a40b51c528c4d13c618830c2),(438,p 0x659314916a40a51c528c4cd24418820c2),(187,p 0xcb262923cd24418820c2),(500,p 0xcae52923cb24418820c2)] ?_
  decide +kernel

theorem step24179 : Forces 13 101 9 [1,2,0,0,0,6,0,7,5,8,0,4] [] Required := by
  refine priced 80 [(3,p 0x64c5a862d231682a49cc44d34618830c2),(2,p 0x64c5a862d231682a49cc44d2c418820c2),(5,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step24180 : Forces 13 101 9 [1,2,0,0,0,6,0,7,5,0,8,4] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step10962 : Forces 13 101 8 [1,2,0,0,0,6,0,7,5,0,0,4] [] Required := by
  refine splitGap ?_ step24174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24175⟩, step24176⟩, step24177⟩, True.intro⟩, step24178⟩, True.intro⟩, True.intro⟩, step24179⟩, step24180⟩, True.intro⟩
  decide +kernel

theorem step10963 : Forces 13 101 8 [1,2,0,0,0,6,0,0,5,7,0,4] [] Required := by
  refine priced 6 [(1,p 0xc98b50c5a4aa641cc3cd24418820c2)] ?_
  decide +kernel

theorem step24181 : Forces 13 101 9 [1,2,0,0,0,6,0,0,5,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24182 : Forces 13 101 9 [1,2,8,0,0,6,0,0,5,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step54162 : Forces 13 101 10 [1,2,0,8,0,6,0,0,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54163 : Forces 13 101 10 [1,2,9,8,0,6,0,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105110 : Forces 13 101 11 [1,2,0,8,9,6,0,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step105111 : Forces 13 101 11 [1,2,10,8,9,6,0,0,5,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step258250 : Forces 13 101 13 [1,2,0,8,9,6,10,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258251 : Forces 13 101 13 [1,2,12,8,9,6,10,0,5,0,7,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step258252 : Forces 13 101 13 [1,2,0,8,9,6,10,12,5,0,7,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step258253 : Forces 13 101 13 [1,2,0,8,9,6,10,0,5,12,7,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step170652 : Forces 13 101 12 [1,2,0,8,9,6,10,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258252⟩, True.intro⟩, step258253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105112 : Forces 13 101 11 [1,2,0,8,9,6,10,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170652
  decide +kernel

theorem step105113 : Forces 13 101 11 [1,2,0,8,9,6,0,10,5,0,7,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step105114 : Forces 13 101 11 [1,2,0,8,9,6,0,0,5,10,7,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step54164 : Forces 13 101 10 [1,2,0,8,9,6,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step105110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105112⟩, step105113⟩, True.intro⟩, step105114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105115 : Forces 13 101 11 [1,2,0,8,0,6,9,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step105116 : Forces 13 101 11 [1,2,10,8,0,6,9,0,5,0,7,4] [] Required := by
  refine priced 25 [(1,p 0xc98a495250712830f1ca40c51852882942),(3,p 0x193149264a0e21061e3148),(3,p 0x4210)] ?_
  decide +kernel

theorem step258254 : Forces 13 101 13 [1,2,0,8,10,6,9,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258255 : Forces 13 101 13 [1,2,12,8,10,6,9,0,5,0,7,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step258256 : Forces 13 101 13 [1,2,0,8,10,6,9,12,5,0,7,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c628c3c718838c2)] ?_
  decide +kernel

theorem step258257 : Forces 13 101 13 [1,2,0,8,10,6,9,0,5,12,7,4] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step170653 : Forces 13 101 12 [1,2,0,8,10,6,9,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258256⟩, True.intro⟩, step258257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105117 : Forces 13 101 11 [1,2,0,8,10,6,9,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170653
  decide +kernel

theorem step105118 : Forces 13 101 11 [1,2,0,8,0,6,9,10,5,0,7,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step105119 : Forces 13 101 11 [1,2,0,8,0,6,9,0,5,10,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step54165 : Forces 13 101 10 [1,2,0,8,0,6,9,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step105115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105116⟩, True.intro⟩, step105117⟩, True.intro⟩, True.intro⟩, step105118⟩, True.intro⟩, step105119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105120 : Forces 13 101 11 [1,2,0,8,0,6,0,9,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105121 : Forces 13 101 11 [1,2,10,8,0,6,0,9,5,0,7,4] [] Required := by
  refine priced 8 [(1,p 0xc98a48b520992730f18a40a51852882942),(1,p 0x39ce)] ?_
  decide +kernel

theorem step105122 : Forces 13 101 11 [1,2,0,8,10,6,0,9,5,0,7,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step105123 : Forces 13 101 11 [1,2,0,8,0,6,10,9,5,0,7,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step105124 : Forces 13 101 11 [1,2,0,8,0,6,0,9,5,10,7,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step54166 : Forces 13 101 10 [1,2,0,8,0,6,0,9,5,0,7,4] [] Required := by
  refine splitGap ?_ step105120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105121⟩, True.intro⟩, step105122⟩, True.intro⟩, step105123⟩, True.intro⟩, True.intro⟩, step105124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54167 : Forces 13 101 10 [1,2,0,8,0,6,0,0,5,9,7,4] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step24183 : Forces 13 101 9 [1,2,0,8,0,6,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step54162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54163⟩, True.intro⟩, step54164⟩, True.intro⟩, step54165⟩, step54166⟩, True.intro⟩, step54167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54168 : Forces 13 101 10 [1,2,0,0,8,6,0,0,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step54169 : Forces 13 101 10 [1,2,9,0,8,6,0,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105125 : Forces 13 101 11 [1,2,0,9,8,6,0,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step105126 : Forces 13 101 11 [1,2,10,9,8,6,0,0,5,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step258258 : Forces 13 101 13 [1,2,0,9,8,6,10,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258259 : Forces 13 101 13 [1,2,12,9,8,6,10,0,5,0,7,4] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step258260 : Forces 13 101 13 [1,2,0,9,8,6,10,12,5,0,7,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step258261 : Forces 13 101 13 [1,2,0,9,8,6,10,0,5,12,7,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step170654 : Forces 13 101 12 [1,2,0,9,8,6,10,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258260⟩, True.intro⟩, step258261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105127 : Forces 13 101 11 [1,2,0,9,8,6,10,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170654
  decide +kernel

theorem step105128 : Forces 13 101 11 [1,2,0,9,8,6,0,10,5,0,7,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step105129 : Forces 13 101 11 [1,2,0,9,8,6,0,0,5,10,7,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step54170 : Forces 13 101 10 [1,2,0,9,8,6,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step105125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105127⟩, step105128⟩, True.intro⟩, step105129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105130 : Forces 13 101 11 [1,2,0,0,8,6,9,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step105131 : Forces 13 101 11 [1,2,10,0,8,6,9,0,5,0,7,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step258262 : Forces 13 101 13 [1,2,0,10,8,6,9,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258263 : Forces 13 101 13 [1,2,12,10,8,6,9,0,5,0,7,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step258264 : Forces 13 101 13 [1,2,0,10,8,6,9,12,5,0,7,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c628c3c718838c2)] ?_
  decide +kernel

theorem step258265 : Forces 13 101 13 [1,2,0,10,8,6,9,0,5,12,7,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step170655 : Forces 13 101 12 [1,2,0,10,8,6,9,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258264⟩, True.intro⟩, step258265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105132 : Forces 13 101 11 [1,2,0,10,8,6,9,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170655
  decide +kernel

theorem step105133 : Forces 13 101 11 [1,2,0,0,8,6,9,10,5,0,7,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step105134 : Forces 13 101 11 [1,2,0,0,8,6,9,0,5,10,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step54171 : Forces 13 101 10 [1,2,0,0,8,6,9,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step105130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105131⟩, step105132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105133⟩, True.intro⟩, step105134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54172 : Forces 13 101 10 [1,2,0,0,8,6,0,9,5,0,7,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step54173 : Forces 13 101 10 [1,2,0,0,8,6,0,0,5,9,7,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step24184 : Forces 13 101 9 [1,2,0,0,8,6,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step54168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54169⟩, step54170⟩, True.intro⟩, True.intro⟩, step54171⟩, step54172⟩, True.intro⟩, step54173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54174 : Forces 13 101 10 [1,2,0,0,0,6,8,0,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step54175 : Forces 13 101 10 [1,2,9,0,0,6,8,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105135 : Forces 13 101 11 [1,2,0,9,0,6,8,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step105136 : Forces 13 101 11 [1,2,10,9,0,6,8,0,5,0,7,4] [] Required := by
  refine priced 25 [(1,p 0xc98a495250712830f1ca40c51852882942),(3,p 0x193149264a0e21061e3148),(3,p 0x4210)] ?_
  decide +kernel

theorem step258266 : Forces 13 101 13 [1,2,0,9,10,6,8,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258267 : Forces 13 101 13 [1,2,12,9,10,6,8,0,5,0,7,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step258268 : Forces 13 101 13 [1,2,0,9,10,6,8,12,5,0,7,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step258269 : Forces 13 101 13 [1,2,0,9,10,6,8,0,5,12,7,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step170656 : Forces 13 101 12 [1,2,0,9,10,6,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258268⟩, True.intro⟩, step258269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105137 : Forces 13 101 11 [1,2,0,9,10,6,8,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170656
  decide +kernel

theorem step105138 : Forces 13 101 11 [1,2,0,9,0,6,8,10,5,0,7,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step105139 : Forces 13 101 11 [1,2,0,9,0,6,8,0,5,10,7,4] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step54176 : Forces 13 101 10 [1,2,0,9,0,6,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step105135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105136⟩, True.intro⟩, step105137⟩, True.intro⟩, True.intro⟩, step105138⟩, True.intro⟩, step105139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105140 : Forces 13 101 11 [1,2,0,0,9,6,8,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step105141 : Forces 13 101 11 [1,2,10,0,9,6,8,0,5,0,7,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step258270 : Forces 13 101 13 [1,2,0,10,9,6,8,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258271 : Forces 13 101 13 [1,2,12,10,9,6,8,0,5,0,7,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step258272 : Forces 13 101 13 [1,2,0,10,9,6,8,12,5,0,7,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step258273 : Forces 13 101 13 [1,2,0,10,9,6,8,0,5,12,7,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step170657 : Forces 13 101 12 [1,2,0,10,9,6,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258272⟩, True.intro⟩, step258273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105142 : Forces 13 101 11 [1,2,0,10,9,6,8,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170657
  decide +kernel

theorem step105143 : Forces 13 101 11 [1,2,0,0,9,6,8,10,5,0,7,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step105144 : Forces 13 101 11 [1,2,0,0,9,6,8,0,5,10,7,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step54177 : Forces 13 101 10 [1,2,0,0,9,6,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step105140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105141⟩, step105142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105143⟩, True.intro⟩, step105144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54178 : Forces 13 101 10 [1,2,0,0,0,6,8,9,5,0,7,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step54179 : Forces 13 101 10 [1,2,0,0,0,6,8,0,5,9,7,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step24185 : Forces 13 101 9 [1,2,0,0,0,6,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step54174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54175⟩, step54176⟩, step54177⟩, True.intro⟩, True.intro⟩, step54178⟩, True.intro⟩, step54179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54180 : Forces 13 101 10 [1,2,0,0,0,6,0,8,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step54181 : Forces 13 101 10 [1,2,9,0,0,6,0,8,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105145 : Forces 13 101 11 [1,2,0,9,0,6,0,8,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105146 : Forces 13 101 11 [1,2,10,9,0,6,0,8,5,0,7,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step105147 : Forces 13 101 11 [1,2,0,9,10,6,0,8,5,0,7,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step105148 : Forces 13 101 11 [1,2,0,9,0,6,10,8,5,0,7,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step105149 : Forces 13 101 11 [1,2,0,9,0,6,0,8,5,10,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54182 : Forces 13 101 10 [1,2,0,9,0,6,0,8,5,0,7,4] [] Required := by
  refine splitGap ?_ step105145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105146⟩, True.intro⟩, step105147⟩, True.intro⟩, step105148⟩, True.intro⟩, True.intro⟩, step105149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105150 : Forces 13 101 11 [1,2,0,0,9,6,0,8,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step105151 : Forces 13 101 11 [1,2,10,0,9,6,0,8,5,0,7,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step105152 : Forces 13 101 11 [1,2,0,10,9,6,0,8,5,0,7,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step105153 : Forces 13 101 11 [1,2,0,0,9,6,10,8,5,0,7,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step105154 : Forces 13 101 11 [1,2,0,0,9,6,0,8,5,10,7,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step54183 : Forces 13 101 10 [1,2,0,0,9,6,0,8,5,0,7,4] [] Required := by
  refine splitGap ?_ step105150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105151⟩, step105152⟩, True.intro⟩, True.intro⟩, step105153⟩, True.intro⟩, True.intro⟩, step105154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54184 : Forces 13 101 10 [1,2,0,0,0,6,9,8,5,0,7,4] [] Required := by
  refine priced 9997 [(256,p 0x19314918a40b51c528c4d134618830c2),(513,p 0x64c524529044d24418820c2),(513,p 0x64b52452903cd24418820c2),(256,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step54185 : Forces 13 101 10 [1,2,0,0,0,6,0,8,5,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24186 : Forces 13 101 9 [1,2,0,0,0,6,0,8,5,0,7,4] [] Required := by
  refine splitGap ?_ step54180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54181⟩, step54182⟩, step54183⟩, True.intro⟩, step54184⟩, True.intro⟩, True.intro⟩, step54185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24187 : Forces 13 101 9 [1,2,0,0,0,6,0,0,5,8,7,4] [] Required := by
  refine priced 10000 [(417,p 0xba641cc3cd24418820c2),(833,p 0xaa641cc3cd24418820c2),(417,p 0x9a239cc3cd1c318818c2),(416,p 0x99e39cc34d1c318818c2)] ?_
  decide +kernel

theorem step10964 : Forces 13 101 8 [1,2,0,0,0,6,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step24181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24182⟩, step24183⟩, step24184⟩, True.intro⟩, step24185⟩, step24186⟩, True.intro⟩, step24187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4342 : Forces 13 101 7 [1,2,0,0,0,6,0,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step10957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10958⟩, step10959⟩, step10960⟩, True.intro⟩, step10961⟩, step10962⟩, True.intro⟩, step10963⟩, step10964⟩, True.intro⟩
  decide +kernel

end Pure13L101
