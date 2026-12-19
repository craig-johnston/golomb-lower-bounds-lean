import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30282 : Forces 14 118 11 [1,3,0,0,0,7,0,0,5,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step30283 : Forces 14 118 11 [1,3,10,0,0,7,0,0,5,0,9,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x2e52924d11ce61a58841842082102),(2857,p 0x2a52924cf1ce61a2108)] ?_
  decide +kernel

theorem step55875 : Forces 14 118 12 [1,3,0,10,0,7,0,0,5,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step55876 : Forces 14 118 12 [1,3,11,10,0,7,0,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step96231 : Forces 14 118 13 [1,3,0,10,11,7,0,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step96232 : Forces 14 118 13 [1,3,12,10,11,7,0,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step138027 : Forces 14 118 14 [1,3,0,10,11,7,12,0,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step138028 : Forces 14 118 14 [1,3,13,10,11,7,12,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step138029 : Forces 14 118 14 [1,3,0,10,11,7,12,13,5,0,9,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step138030 : Forces 14 118 14 [1,3,0,10,11,7,12,0,5,13,9,6,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step96233 : Forces 14 118 13 [1,3,0,10,11,7,12,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step138027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138029⟩, True.intro⟩, step138030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96234 : Forces 14 118 13 [1,3,0,10,11,7,0,12,5,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step96235 : Forces 14 118 13 [1,3,0,10,11,7,0,0,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55877 : Forces 14 118 12 [1,3,0,10,11,7,0,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step96231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96233⟩, step96234⟩, True.intro⟩, step96235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96236 : Forces 14 118 13 [1,3,0,10,0,7,11,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step96237 : Forces 14 118 13 [1,3,12,10,0,7,11,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step138031 : Forces 14 118 14 [1,3,0,10,12,7,11,0,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step138032 : Forces 14 118 14 [1,3,13,10,12,7,11,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step138033 : Forces 14 118 14 [1,3,0,10,12,7,11,13,5,0,9,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step138034 : Forces 14 118 14 [1,3,0,10,12,7,11,0,5,13,9,6,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step96238 : Forces 14 118 13 [1,3,0,10,12,7,11,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step138031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138033⟩, True.intro⟩, step138034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96239 : Forces 14 118 13 [1,3,0,10,0,7,11,12,5,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step96240 : Forces 14 118 13 [1,3,0,10,0,7,11,0,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55878 : Forces 14 118 12 [1,3,0,10,0,7,11,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step96236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96237⟩, True.intro⟩, step96238⟩, True.intro⟩, True.intro⟩, step96239⟩, True.intro⟩, step96240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96241 : Forces 14 118 13 [1,3,0,10,0,7,0,11,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step96242 : Forces 14 118 13 [1,3,12,10,0,7,0,11,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step138035 : Forces 14 118 14 [1,3,0,10,12,7,0,11,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step138036 : Forces 14 118 14 [1,3,13,10,12,7,0,11,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step138037 : Forces 14 118 14 [1,3,0,10,12,7,13,11,5,0,9,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step138038 : Forces 14 118 14 [1,3,0,10,12,7,0,11,5,13,9,6,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step96243 : Forces 14 118 13 [1,3,0,10,12,7,0,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step138035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138037⟩, True.intro⟩, True.intro⟩, step138038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138039 : Forces 14 118 14 [1,3,0,10,0,7,12,11,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step138040 : Forces 14 118 14 [1,3,13,10,0,7,12,11,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step138041 : Forces 14 118 14 [1,3,0,10,13,7,12,11,5,0,9,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step138042 : Forces 14 118 14 [1,3,0,10,0,7,12,11,5,13,9,6,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step96244 : Forces 14 118 13 [1,3,0,10,0,7,12,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step138039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138040⟩, True.intro⟩, step138041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96245 : Forces 14 118 13 [1,3,0,10,0,7,0,11,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55879 : Forces 14 118 12 [1,3,0,10,0,7,0,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step96241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96242⟩, True.intro⟩, step96243⟩, True.intro⟩, step96244⟩, True.intro⟩, True.intro⟩, step96245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55880 : Forces 14 118 12 [1,3,0,10,0,7,0,0,5,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step30284 : Forces 14 118 11 [1,3,0,10,0,7,0,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step55875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55876⟩, True.intro⟩, step55877⟩, True.intro⟩, step55878⟩, step55879⟩, True.intro⟩, step55880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30285 : Forces 14 118 11 [1,3,0,0,10,7,0,0,5,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step30286 : Forces 14 118 11 [1,3,0,0,0,7,10,0,5,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step30287 : Forces 14 118 11 [1,3,0,0,0,7,0,10,5,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step30288 : Forces 14 118 11 [1,3,0,0,0,7,0,0,5,10,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step16406 : Forces 14 118 10 [1,3,0,0,0,7,0,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step30282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30283⟩, step30284⟩, step30285⟩, True.intro⟩, step30286⟩, step30287⟩, True.intro⟩, step30288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16407 : Forces 14 118 10 [1,3,0,0,0,0,7,0,5,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step30289 : Forces 14 118 11 [1,3,9,0,0,0,7,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step30290 : Forces 14 118 11 [1,3,9,10,0,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(1429,p 0xdae52924c941c79e2948),(1428,p 0xdaa52924c841c79a2948)] ?_
  decide +kernel

theorem step55881 : Forces 14 118 12 [1,3,9,0,10,0,7,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step55882 : Forces 14 118 12 [1,3,9,11,10,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step163970 : Forces 14 118 15 [1,3,9,0,10,11,7,0,5,0,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step163971 : Forces 14 118 15 [1,3,9,14,10,11,7,0,5,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a)] ?_
  decide +kernel

theorem step163972 : Forces 14 118 15 [1,3,9,0,10,11,7,14,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step174935 : Forces 14 118 16 [1,3,9,0,10,11,7,0,5,14,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174936 : Forces 14 118 16 [1,3,9,15,10,11,7,0,5,14,0,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step181563 : Forces 14 118 17 [1,3,9,0,10,11,7,15,5,14,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181564 : Forces 14 118 17 [1,3,9,16,10,11,7,15,5,14,0,6,2] [] Required := by
  refine collision 1 5 5 9 38 ?_
  decide +kernel

theorem step181565 : Forces 14 118 17 [1,3,9,0,10,11,7,15,5,14,16,6,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step174937 : Forces 14 118 16 [1,3,9,0,10,11,7,15,5,14,0,6,2] [] Required := by
  refine splitGap ?_ step181563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174938 : Forces 14 118 16 [1,3,9,0,10,11,7,0,5,14,15,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step163973 : Forces 14 118 15 [1,3,9,0,10,11,7,0,5,14,0,6,2] [] Required := by
  refine splitGap ?_ step174935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174937⟩, True.intro⟩, True.intro⟩, step174938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174939 : Forces 14 118 16 [1,3,9,0,10,11,7,0,5,0,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step174940 : Forces 14 118 16 [1,3,9,15,10,11,7,0,5,0,14,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step174941 : Forces 14 118 16 [1,3,9,0,10,11,7,15,5,0,14,6,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step174942 : Forces 14 118 16 [1,3,9,0,10,11,7,0,5,15,14,6,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step163974 : Forces 14 118 15 [1,3,9,0,10,11,7,0,5,0,14,6,2] [] Required := by
  refine splitGap ?_ step174939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174941⟩, True.intro⟩, step174942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138043 : Forces 14 118 14 [1,3,9,0,10,11,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step163970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step163971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163972⟩, True.intro⟩, step163973⟩, step163974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96246 : Forces 14 118 13 [1,3,9,0,10,11,7,0,5,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step138043
  decide +kernel

theorem step55883 : Forces 14 118 12 [1,3,9,0,10,11,7,0,5,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step96246
  decide +kernel

theorem step55884 : Forces 14 118 12 [1,3,9,0,10,0,7,11,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5063182108)] ?_
  decide +kernel

theorem step55885 : Forces 14 118 12 [1,3,9,0,10,0,7,0,5,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step163975 : Forces 14 118 15 [1,3,9,0,10,0,7,0,5,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step163976 : Forces 14 118 15 [1,3,9,14,10,0,7,0,5,0,11,6,2] [] Required := by
  refine priced 9 [(1,p 0xd96a493250722398a),(1,p 0xb94a49325071e398a)] ?_
  decide +kernel

theorem step174943 : Forces 14 118 16 [1,3,9,0,10,14,7,0,5,0,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step174944 : Forces 14 118 16 [1,3,9,15,10,14,7,0,5,0,11,6,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step174945 : Forces 14 118 16 [1,3,9,0,10,14,7,15,5,0,11,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x5ca52458841842082102),(2857,p 0x54a5242108)] ?_
  decide +kernel

theorem step174946 : Forces 14 118 16 [1,3,9,0,10,14,7,0,5,15,11,6,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step163977 : Forces 14 118 15 [1,3,9,0,10,14,7,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step174943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174945⟩, True.intro⟩, step174946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163978 : Forces 14 118 15 [1,3,9,0,10,0,7,14,5,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step163979 : Forces 14 118 15 [1,3,9,0,10,0,7,0,5,14,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step138044 : Forces 14 118 14 [1,3,9,0,10,0,7,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step163975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step163976⟩, True.intro⟩, step163977⟩, True.intro⟩, step163978⟩, True.intro⟩, step163979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96247 : Forces 14 118 13 [1,3,9,0,10,0,7,0,5,0,11,6,2] [] Required := by
  refine advance 0 3 ?_ step138044
  decide +kernel

theorem step55886 : Forces 14 118 12 [1,3,9,0,10,0,7,0,5,0,11,6,2] [] Required := by
  refine advance 1 3 ?_ step96247
  decide +kernel

theorem step30291 : Forces 14 118 11 [1,3,9,0,10,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step55882⟩, True.intro⟩, step55883⟩, True.intro⟩, step55884⟩, True.intro⟩, step55885⟩, step55886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55887 : Forces 14 118 12 [1,3,9,0,0,10,7,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step55888 : Forces 14 118 12 [1,3,9,11,0,10,7,0,5,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa495290712830f1ca40c51852882942),(1,p 0x6d72949264a0e21061a2948)] ?_
  decide +kernel

theorem step163980 : Forces 14 118 15 [1,3,9,0,11,10,7,0,5,0,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step163981 : Forces 14 118 15 [1,3,9,14,11,10,7,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1b6cd524a948389418420a),(834,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step163982 : Forces 14 118 15 [1,3,9,0,11,10,7,14,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step174947 : Forces 14 118 16 [1,3,9,0,11,10,7,0,5,14,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174948 : Forces 14 118 16 [1,3,9,15,11,10,7,0,5,14,0,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step181566 : Forces 14 118 17 [1,3,9,0,11,10,7,15,5,14,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181567 : Forces 14 118 17 [1,3,9,16,11,10,7,15,5,14,0,6,2] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step181568 : Forces 14 118 17 [1,3,9,0,11,10,7,15,5,14,16,6,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step174949 : Forces 14 118 16 [1,3,9,0,11,10,7,15,5,14,0,6,2] [] Required := by
  refine splitGap ?_ step181566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174950 : Forces 14 118 16 [1,3,9,0,11,10,7,0,5,14,15,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step163983 : Forces 14 118 15 [1,3,9,0,11,10,7,0,5,14,0,6,2] [] Required := by
  refine splitGap ?_ step174947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174949⟩, True.intro⟩, True.intro⟩, step174950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174951 : Forces 14 118 16 [1,3,9,0,11,10,7,0,5,0,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step174952 : Forces 14 118 16 [1,3,9,15,11,10,7,0,5,0,14,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step174953 : Forces 14 118 16 [1,3,9,0,11,10,7,15,5,0,14,6,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step174954 : Forces 14 118 16 [1,3,9,0,11,10,7,0,5,15,14,6,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step163984 : Forces 14 118 15 [1,3,9,0,11,10,7,0,5,0,14,6,2] [] Required := by
  refine splitGap ?_ step174951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174953⟩, True.intro⟩, step174954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138045 : Forces 14 118 14 [1,3,9,0,11,10,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step163980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step163981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163982⟩, True.intro⟩, step163983⟩, step163984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96248 : Forces 14 118 13 [1,3,9,0,11,10,7,0,5,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step138045
  decide +kernel

theorem step55889 : Forces 14 118 12 [1,3,9,0,11,10,7,0,5,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step96248
  decide +kernel

theorem step55890 : Forces 14 118 12 [1,3,9,0,0,10,7,11,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x17294a162108)] ?_
  decide +kernel

theorem step55891 : Forces 14 118 12 [1,3,9,0,0,10,7,0,5,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step55892 : Forces 14 118 12 [1,3,9,0,0,10,7,0,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step30292 : Forces 14 118 11 [1,3,9,0,0,10,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step55888⟩, step55889⟩, True.intro⟩, True.intro⟩, step55890⟩, True.intro⟩, step55891⟩, step55892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30293 : Forces 14 118 11 [1,3,9,0,0,0,7,10,5,0,0,6,2] [] Required := by
  refine priced 10001 [(667,p 0x1b5ca52479a58841842082102),(666,p 0x1b5ca52479658841842082102),(667,p 0x1b54a5247962108),(2000,p 0x1754a5247962108),(667,p 0x5ca5287962108)] ?_
  decide +kernel

theorem step30294 : Forces 14 118 11 [1,3,9,0,0,0,7,0,5,10,0,6,2] [] Required := by
  refine priced 10003 [(1053,p 0x6cd5a86ad254a41c99e68a41852082902),(526,p 0x5ad64c841c7962108),(1053,p 0x1a294a)] ?_
  decide +kernel

theorem step30295 : Forces 14 118 11 [1,3,9,0,0,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 8 [(1,p 0x325a924c941c79e58841842082102),(1,p 0xa94a49321071e5922106),(1,p 0x14a5084207962108)] ?_
  decide +kernel

theorem step16408 : Forces 14 118 10 [1,3,9,0,0,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30290⟩, step30291⟩, step30292⟩, True.intro⟩, step30293⟩, True.intro⟩, step30294⟩, step30295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30296 : Forces 14 118 11 [1,3,0,9,0,0,7,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step30297 : Forces 14 118 11 [1,3,10,9,0,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(1429,p 0xdae52924c941c79e2948),(1428,p 0xdaa52924c841c79a2948)] ?_
  decide +kernel

theorem step55893 : Forces 14 118 12 [1,3,0,9,10,0,7,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step55894 : Forces 14 118 12 [1,3,11,9,10,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step96249 : Forces 14 118 13 [1,3,0,9,10,11,7,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step96250 : Forces 14 118 13 [1,3,12,9,10,11,7,0,5,0,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step96251 : Forces 14 118 13 [1,3,0,9,10,11,7,12,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step96252 : Forces 14 118 13 [1,3,0,9,10,11,7,0,5,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96253 : Forces 14 118 13 [1,3,0,9,10,11,7,0,5,0,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step55895 : Forces 14 118 12 [1,3,0,9,10,11,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96251⟩, True.intro⟩, step96252⟩, step96253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96254 : Forces 14 118 13 [1,3,0,9,10,0,7,11,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step96255 : Forces 14 118 13 [1,3,12,9,10,0,7,11,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step96256 : Forces 14 118 13 [1,3,0,9,10,12,7,11,5,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step96257 : Forces 14 118 13 [1,3,0,9,10,0,7,11,5,12,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0x1b356a1ab48c5a05ace4c831439882c518828c2),(833,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step96258 : Forces 14 118 13 [1,3,0,9,10,0,7,11,5,0,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step55896 : Forces 14 118 12 [1,3,0,9,10,0,7,11,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96255⟩, True.intro⟩, True.intro⟩, step96256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96257⟩, step96258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55897 : Forces 14 118 12 [1,3,0,9,10,0,7,0,5,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step55898 : Forces 14 118 12 [1,3,0,9,10,0,7,0,5,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step30298 : Forces 14 118 11 [1,3,0,9,10,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55894⟩, True.intro⟩, True.intro⟩, step55895⟩, True.intro⟩, step55896⟩, True.intro⟩, step55897⟩, step55898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55899 : Forces 14 118 12 [1,3,0,9,0,10,7,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step55900 : Forces 14 118 12 [1,3,11,9,0,10,7,0,5,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa495290712830f1ca40c51852882942),(1,p 0x6d72949264a0e21061a2948)] ?_
  decide +kernel

theorem step96259 : Forces 14 118 13 [1,3,0,9,11,10,7,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step96260 : Forces 14 118 13 [1,3,12,9,11,10,7,0,5,0,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step96261 : Forces 14 118 13 [1,3,0,9,11,10,7,12,5,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step96262 : Forces 14 118 13 [1,3,0,9,11,10,7,0,5,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step96263 : Forces 14 118 13 [1,3,0,9,11,10,7,0,5,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step55901 : Forces 14 118 12 [1,3,0,9,11,10,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96261⟩, True.intro⟩, step96262⟩, step96263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96264 : Forces 14 118 13 [1,3,0,9,0,10,7,11,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step96265 : Forces 14 118 13 [1,3,12,9,0,10,7,11,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step138046 : Forces 14 118 14 [1,3,0,9,12,10,7,11,5,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step138047 : Forces 14 118 14 [1,3,13,9,12,10,7,11,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step138048 : Forces 14 118 14 [1,3,0,9,12,10,7,11,5,13,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138049 : Forces 14 118 14 [1,3,0,9,12,10,7,11,5,0,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step96266 : Forces 14 118 13 [1,3,0,9,12,10,7,11,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step138046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138048⟩, step138049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96267 : Forces 14 118 13 [1,3,0,9,0,10,7,11,5,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step96268 : Forces 14 118 13 [1,3,0,9,0,10,7,11,5,0,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step55902 : Forces 14 118 12 [1,3,0,9,0,10,7,11,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96265⟩, True.intro⟩, step96266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96267⟩, step96268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55903 : Forces 14 118 12 [1,3,0,9,0,10,7,0,5,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e29061e39482c518828c2)] ?_
  decide +kernel

theorem step55904 : Forces 14 118 12 [1,3,0,9,0,10,7,0,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step30299 : Forces 14 118 11 [1,3,0,9,0,10,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55900⟩, True.intro⟩, step55901⟩, True.intro⟩, True.intro⟩, step55902⟩, True.intro⟩, step55903⟩, step55904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55905 : Forces 14 118 12 [1,3,0,9,0,0,7,10,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step55906 : Forces 14 118 12 [1,3,11,9,0,0,7,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step96269 : Forces 14 118 13 [1,3,0,9,11,0,7,10,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step96270 : Forces 14 118 13 [1,3,12,9,11,0,7,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step138050 : Forces 14 118 14 [1,3,0,9,11,12,7,10,5,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step138051 : Forces 14 118 14 [1,3,13,9,11,12,7,10,5,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step138052 : Forces 14 118 14 [1,3,0,9,11,12,7,10,5,13,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step138053 : Forces 14 118 14 [1,3,0,9,11,12,7,10,5,0,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step96271 : Forces 14 118 13 [1,3,0,9,11,12,7,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step138050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138052⟩, step138053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96272 : Forces 14 118 13 [1,3,0,9,11,0,7,10,5,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step96273 : Forces 14 118 13 [1,3,0,9,11,0,7,10,5,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step55907 : Forces 14 118 12 [1,3,0,9,11,0,7,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96270⟩, True.intro⟩, True.intro⟩, step96271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96272⟩, step96273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96274 : Forces 14 118 13 [1,3,0,9,0,11,7,10,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step96275 : Forces 14 118 13 [1,3,12,9,0,11,7,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step138054 : Forces 14 118 14 [1,3,0,9,12,11,7,10,5,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step138055 : Forces 14 118 14 [1,3,13,9,12,11,7,10,5,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step138056 : Forces 14 118 14 [1,3,0,9,12,11,7,10,5,13,0,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step138057 : Forces 14 118 14 [1,3,0,9,12,11,7,10,5,0,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step96276 : Forces 14 118 13 [1,3,0,9,12,11,7,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step138054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138056⟩, step138057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96277 : Forces 14 118 13 [1,3,0,9,0,11,7,10,5,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step96278 : Forces 14 118 13 [1,3,0,9,0,11,7,10,5,0,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step55908 : Forces 14 118 12 [1,3,0,9,0,11,7,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96275⟩, True.intro⟩, step96276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96277⟩, step96278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55909 : Forces 14 118 12 [1,3,0,9,0,0,7,10,5,11,0,6,2] [] Required := by
  refine priced 9997 [(221,p 0x366ad435691ab40b59caa6414834618830c2),(73,p 0x366ad435691ab40b59caa6414834518828c2),(441,p 0x1b356a1ab48b5a09a239482c518828c2),(441,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step55910 : Forces 14 118 12 [1,3,0,9,0,0,7,10,5,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step30300 : Forces 14 118 11 [1,3,0,9,0,0,7,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55906⟩, True.intro⟩, step55907⟩, step55908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55909⟩, step55910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30301 : Forces 14 118 11 [1,3,0,9,0,0,7,0,5,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step55911 : Forces 14 118 12 [1,3,0,9,0,0,7,0,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step55912 : Forces 14 118 12 [1,3,11,9,0,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x2e52924c941c79e2948),(1,p 0x2e52924c841c79e2948),(1,p 0x2e52924c841c7962948)] ?_
  decide +kernel

theorem step96279 : Forces 14 118 13 [1,3,0,9,11,0,7,0,5,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step96280 : Forces 14 118 13 [1,3,12,9,11,0,7,0,5,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step138058 : Forces 14 118 14 [1,3,0,9,11,12,7,0,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step138059 : Forces 14 118 14 [1,3,13,9,11,12,7,0,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step138060 : Forces 14 118 14 [1,3,0,9,11,12,7,13,5,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step138061 : Forces 14 118 14 [1,3,0,9,11,12,7,0,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step96281 : Forces 14 118 13 [1,3,0,9,11,12,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step138058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138060⟩, True.intro⟩, step138061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138062 : Forces 14 118 14 [1,3,0,9,11,0,7,12,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step138063 : Forces 14 118 14 [1,3,13,9,11,0,7,12,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step138064 : Forces 14 118 14 [1,3,0,9,11,13,7,12,5,0,10,6,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step138065 : Forces 14 118 14 [1,3,0,9,11,0,7,12,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step96282 : Forces 14 118 13 [1,3,0,9,11,0,7,12,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step138062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138063⟩, True.intro⟩, True.intro⟩, step138064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96283 : Forces 14 118 13 [1,3,0,9,11,0,7,0,5,12,10,6,2] [] Required := by
  refine priced 9999 [(833,p 0x2e520e4c831439882c518828c2),(278,p 0x2a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step55913 : Forces 14 118 12 [1,3,0,9,11,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step96279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96280⟩, True.intro⟩, True.intro⟩, step96281⟩, True.intro⟩, step96282⟩, True.intro⟩, step96283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55914 : Forces 14 118 12 [1,3,0,9,0,11,7,0,5,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step55915 : Forces 14 118 12 [1,3,0,9,0,0,7,11,5,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step55916 : Forces 14 118 12 [1,3,0,9,0,0,7,0,5,11,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step30302 : Forces 14 118 11 [1,3,0,9,0,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step55911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55912⟩, True.intro⟩, step55913⟩, step55914⟩, True.intro⟩, step55915⟩, True.intro⟩, step55916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16409 : Forces 14 118 10 [1,3,0,9,0,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30297⟩, True.intro⟩, step30298⟩, step30299⟩, True.intro⟩, step30300⟩, True.intro⟩, step30301⟩, step30302⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
