import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45144 : Forces 13 101 9 [2,1,0,0,7,0,0,0,5,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step45145 : Forces 13 101 9 [2,1,8,0,7,0,0,0,5,0,6,4] [] Required := by
  refine priced 9998 [(339,p 0x3262925d33c731468a41852082902),(508,p 0x3262925533c731468a41852082902),(339,p 0x3262925533c731458841842082102),(339,p 0x2e529244f3463142108),(339,p 0x14a5113c63182108),(3051,p 0x89e318c),(339,p 0x1e318c)] ?_
  decide +kernel

theorem step93089 : Forces 13 101 10 [2,1,0,8,7,0,0,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step93090 : Forces 13 101 10 [2,1,9,8,7,0,0,0,5,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237916 : Forces 13 101 12 [2,1,0,8,7,9,0,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step237917 : Forces 13 101 12 [2,1,11,8,7,9,0,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step333278 : Forces 13 101 13 [2,1,0,8,7,9,11,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333279 : Forces 13 101 13 [2,1,12,8,7,9,11,0,5,0,6,4] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step333280 : Forces 13 101 13 [2,1,0,8,7,9,11,12,5,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step333281 : Forces 13 101 13 [2,1,0,8,7,9,11,0,5,12,6,4] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step237918 : Forces 13 101 12 [2,1,0,8,7,9,11,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333280⟩, True.intro⟩, step333281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237919 : Forces 13 101 12 [2,1,0,8,7,9,0,11,5,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step237920 : Forces 13 101 12 [2,1,0,8,7,9,0,0,5,11,6,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step156055 : Forces 13 101 11 [2,1,0,8,7,9,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step237916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237918⟩, step237919⟩, True.intro⟩, step237920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93091 : Forces 13 101 10 [2,1,0,8,7,9,0,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156055
  decide +kernel

theorem step93092 : Forces 13 101 10 [2,1,0,8,7,0,9,0,5,0,6,4] [] Required := by
  refine priced 10001 [(556,p 0x19314932520e4c831439882c518828c2),(555,p 0x1931492e4a0e44731439882c518828c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step93093 : Forces 13 101 10 [2,1,0,8,7,0,0,9,5,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step93094 : Forces 13 101 10 [2,1,0,8,7,0,0,0,5,9,6,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step45146 : Forces 13 101 9 [2,1,0,8,7,0,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step93089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93090⟩, True.intro⟩, True.intro⟩, step93091⟩, step93092⟩, step93093⟩, True.intro⟩, step93094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93095 : Forces 13 101 10 [2,1,0,0,7,8,0,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step93096 : Forces 13 101 10 [2,1,9,0,7,8,0,0,5,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237921 : Forces 13 101 12 [2,1,0,9,7,8,0,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step237922 : Forces 13 101 12 [2,1,11,9,7,8,0,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step333282 : Forces 13 101 13 [2,1,0,9,7,8,11,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333283 : Forces 13 101 13 [2,1,12,9,7,8,11,0,5,0,6,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step333284 : Forces 13 101 13 [2,1,0,9,7,8,11,12,5,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step395957 : Forces 13 101 14 [2,1,0,9,7,8,11,0,5,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step395958 : Forces 13 101 14 [2,1,13,9,7,8,11,0,5,12,6,4] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step395959 : Forces 13 101 14 [2,1,0,9,7,8,11,13,5,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step333285 : Forces 13 101 13 [2,1,0,9,7,8,11,0,5,12,6,4] [] Required := by
  refine splitGap ?_ step395957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237923 : Forces 13 101 12 [2,1,0,9,7,8,11,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333284⟩, True.intro⟩, step333285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237924 : Forces 13 101 12 [2,1,0,9,7,8,0,11,5,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step237925 : Forces 13 101 12 [2,1,0,9,7,8,0,0,5,11,6,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step156056 : Forces 13 101 11 [2,1,0,9,7,8,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step237921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237923⟩, step237924⟩, True.intro⟩, step237925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93097 : Forces 13 101 10 [2,1,0,9,7,8,0,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156056
  decide +kernel

theorem step237926 : Forces 13 101 12 [2,1,0,0,7,8,9,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step395960 : Forces 13 101 14 [2,1,11,0,7,8,9,0,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step395961 : Forces 13 101 14 [2,1,11,13,7,8,9,0,5,0,6,4] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step395962 : Forces 13 101 14 [2,1,11,0,7,8,9,13,5,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step395963 : Forces 13 101 14 [2,1,11,0,7,8,9,0,5,13,6,4] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step333286 : Forces 13 101 13 [2,1,11,0,7,8,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step395960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395962⟩, True.intro⟩, step395963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237927 : Forces 13 101 12 [2,1,11,0,7,8,9,0,5,0,6,4] [] Required := by
  refine advance 1 3 ?_ step333286
  decide +kernel

theorem step333287 : Forces 13 101 13 [2,1,0,11,7,8,9,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333288 : Forces 13 101 13 [2,1,12,11,7,8,9,0,5,0,6,4] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step333289 : Forces 13 101 13 [2,1,0,11,7,8,9,12,5,0,6,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step333290 : Forces 13 101 13 [2,1,0,11,7,8,9,0,5,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step237928 : Forces 13 101 12 [2,1,0,11,7,8,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333289⟩, True.intro⟩, step333290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333291 : Forces 13 101 13 [2,1,0,0,7,8,9,11,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step333292 : Forces 13 101 13 [2,1,12,0,7,8,9,11,5,0,6,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step333293 : Forces 13 101 13 [2,1,0,12,7,8,9,11,5,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step333294 : Forces 13 101 13 [2,1,0,0,7,8,9,11,5,12,6,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step237929 : Forces 13 101 12 [2,1,0,0,7,8,9,11,5,0,6,4] [] Required := by
  refine splitGap ?_ step333291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333292⟩, step333293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237930 : Forces 13 101 12 [2,1,0,0,7,8,9,0,5,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step156057 : Forces 13 101 11 [2,1,0,0,7,8,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step237926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237927⟩, step237928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237929⟩, True.intro⟩, step237930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93098 : Forces 13 101 10 [2,1,0,0,7,8,9,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156057
  decide +kernel

theorem step237931 : Forces 13 101 12 [2,1,0,0,7,8,0,9,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step237932 : Forces 13 101 12 [2,1,11,0,7,8,0,9,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step237933 : Forces 13 101 12 [2,1,0,11,7,8,0,9,5,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0xc98a48c520b94730939441c834618830c2),(555,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step237934 : Forces 13 101 12 [2,1,0,0,7,8,11,9,5,0,6,4] [] Required := by
  refine priced 10003 [(370,p 0x326292314814a38f34618828c2),(618,p 0x326292314814a38d2c518828c2),(123,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step237935 : Forces 13 101 12 [2,1,0,0,7,8,0,9,5,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step156058 : Forces 13 101 11 [2,1,0,0,7,8,0,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step237931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237932⟩, step237933⟩, True.intro⟩, True.intro⟩, step237934⟩, True.intro⟩, True.intro⟩, step237935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93099 : Forces 13 101 10 [2,1,0,0,7,8,0,9,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156058
  decide +kernel

theorem step93100 : Forces 13 101 10 [2,1,0,0,7,8,0,0,5,9,6,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step45147 : Forces 13 101 9 [2,1,0,0,7,8,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step93095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93096⟩, step93097⟩, True.intro⟩, True.intro⟩, step93098⟩, step93099⟩, True.intro⟩, step93100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93101 : Forces 13 101 10 [2,1,0,0,7,0,8,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step93102 : Forces 13 101 10 [2,1,9,0,7,0,8,0,5,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237936 : Forces 13 101 12 [2,1,0,9,7,0,8,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step237937 : Forces 13 101 12 [2,1,11,9,7,0,8,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step333295 : Forces 13 101 13 [2,1,0,9,7,11,8,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333296 : Forces 13 101 13 [2,1,12,9,7,11,8,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step333297 : Forces 13 101 13 [2,1,0,9,7,11,8,12,5,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step333298 : Forces 13 101 13 [2,1,0,9,7,11,8,0,5,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step237938 : Forces 13 101 12 [2,1,0,9,7,11,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333297⟩, True.intro⟩, step333298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237939 : Forces 13 101 12 [2,1,0,9,7,0,8,11,5,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step237940 : Forces 13 101 12 [2,1,0,9,7,0,8,0,5,11,6,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step156059 : Forces 13 101 11 [2,1,0,9,7,0,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step237936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237937⟩, True.intro⟩, True.intro⟩, step237938⟩, True.intro⟩, step237939⟩, True.intro⟩, step237940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93103 : Forces 13 101 10 [2,1,0,9,7,0,8,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156059
  decide +kernel

theorem step237941 : Forces 13 101 12 [2,1,0,0,7,9,8,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step395964 : Forces 13 101 14 [2,1,11,0,7,9,8,0,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step395965 : Forces 13 101 14 [2,1,11,13,7,9,8,0,5,0,6,4] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step443276 : Forces 13 101 16 [2,1,11,0,7,9,8,13,5,0,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443277 : Forces 13 101 16 [2,1,11,15,7,9,8,13,5,0,6,4] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step443278 : Forces 13 101 16 [2,1,11,0,7,9,8,13,5,15,6,4] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step429082 : Forces 13 101 15 [2,1,11,0,7,9,8,13,5,0,6,4] [] Required := by
  refine splitGap ?_ step443276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395966 : Forces 13 101 14 [2,1,11,0,7,9,8,13,5,0,6,4] [] Required := by
  refine advance 0 3 ?_ step429082
  decide +kernel

theorem step395967 : Forces 13 101 14 [2,1,11,0,7,9,8,0,5,13,6,4] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step333299 : Forces 13 101 13 [2,1,11,0,7,9,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step395964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395966⟩, True.intro⟩, step395967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237942 : Forces 13 101 12 [2,1,11,0,7,9,8,0,5,0,6,4] [] Required := by
  refine advance 1 3 ?_ step333299
  decide +kernel

theorem step333300 : Forces 13 101 13 [2,1,0,11,7,9,8,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333301 : Forces 13 101 13 [2,1,12,11,7,9,8,0,5,0,6,4] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step333302 : Forces 13 101 13 [2,1,0,11,7,9,8,12,5,0,6,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step333303 : Forces 13 101 13 [2,1,0,11,7,9,8,0,5,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step237943 : Forces 13 101 12 [2,1,0,11,7,9,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333302⟩, True.intro⟩, step333303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237944 : Forces 13 101 12 [2,1,0,0,7,9,8,11,5,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step237945 : Forces 13 101 12 [2,1,0,0,7,9,8,0,5,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step156060 : Forces 13 101 11 [2,1,0,0,7,9,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step237941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237942⟩, step237943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237944⟩, True.intro⟩, step237945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93104 : Forces 13 101 10 [2,1,0,0,7,9,8,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156060
  decide +kernel

theorem step93105 : Forces 13 101 10 [2,1,0,0,7,0,8,9,5,0,6,4] [] Required := by
  refine priced 9999 [(635,p 0x19314918a40b51c992628f2c518828c2),(317,p 0x19314916a40a51c990628f2c518828c2),(159,p 0xa52878c62891c318818c2),(318,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step93106 : Forces 13 101 10 [2,1,0,0,7,0,8,0,5,9,6,4] [] Required := by
  refine priced 10003 [(556,p 0x5ca41c990628f2c518828c2),(555,p 0x54941c78e628d24418820c2),(556,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step45148 : Forces 13 101 9 [2,1,0,0,7,0,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step93101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93102⟩, step93103⟩, True.intro⟩, step93104⟩, True.intro⟩, step93105⟩, True.intro⟩, step93106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45149 : Forces 13 101 9 [2,1,0,0,7,0,0,8,5,0,6,4] [] Required := by
  refine priced 10003 [(417,p 0x32629231482a992628f2c518828c2),(625,p 0x326292314826990628d2c518828c2),(208,p 0x294a2268c62891c318818c2),(417,p 0x318c)] ?_
  decide +kernel

theorem step45150 : Forces 13 101 9 [2,1,0,0,7,0,0,0,5,8,6,4] [] Required := by
  refine priced 10002 [(667,p 0xcaa88e628f2c518828c2),(666,p 0x9a278e628d1c318818c2),(667,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19979 : Forces 13 101 8 [2,1,0,0,7,0,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step45144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45145⟩, step45146⟩, True.intro⟩, step45147⟩, step45148⟩, step45149⟩, True.intro⟩, step45150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45151 : Forces 13 101 9 [2,1,0,0,0,7,0,0,5,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45152 : Forces 13 101 9 [2,1,8,0,0,7,0,0,5,0,6,4] [] Required := by
  refine priced 9999 [(370,p 0x3262925d320e61e68a41852082902),(741,p 0x3262924d320e61e68841842082102),(370,p 0x3262924d11ce61a58841842082102),(371,p 0x14a5131ce7162108),(1852,p 0x44739c294a)] ?_
  decide +kernel

theorem step93107 : Forces 13 101 10 [2,1,0,8,0,7,0,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93108 : Forces 13 101 10 [2,1,9,8,0,7,0,0,5,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237946 : Forces 13 101 12 [2,1,0,8,9,7,0,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step237947 : Forces 13 101 12 [2,1,11,8,9,7,0,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step333304 : Forces 13 101 13 [2,1,0,8,9,7,11,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333305 : Forces 13 101 13 [2,1,12,8,9,7,11,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step333306 : Forces 13 101 13 [2,1,0,8,9,7,11,12,5,0,6,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step333307 : Forces 13 101 13 [2,1,0,8,9,7,11,0,5,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step237948 : Forces 13 101 12 [2,1,0,8,9,7,11,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333306⟩, True.intro⟩, step333307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237949 : Forces 13 101 12 [2,1,0,8,9,7,0,11,5,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step237950 : Forces 13 101 12 [2,1,0,8,9,7,0,0,5,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step156061 : Forces 13 101 11 [2,1,0,8,9,7,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step237946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237948⟩, step237949⟩, True.intro⟩, step237950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93109 : Forces 13 101 10 [2,1,0,8,9,7,0,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156061
  decide +kernel

theorem step237951 : Forces 13 101 12 [2,1,0,8,0,7,9,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step237952 : Forces 13 101 12 [2,1,11,8,0,7,9,0,5,0,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step333308 : Forces 13 101 13 [2,1,0,8,11,7,9,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333309 : Forces 13 101 13 [2,1,12,8,11,7,9,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step333310 : Forces 13 101 13 [2,1,0,8,11,7,9,12,5,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step333311 : Forces 13 101 13 [2,1,0,8,11,7,9,0,5,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step237953 : Forces 13 101 12 [2,1,0,8,11,7,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333310⟩, True.intro⟩, step333311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237954 : Forces 13 101 12 [2,1,0,8,0,7,9,11,5,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step237955 : Forces 13 101 12 [2,1,0,8,0,7,9,0,5,11,6,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step156062 : Forces 13 101 11 [2,1,0,8,0,7,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step237951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237952⟩, True.intro⟩, step237953⟩, True.intro⟩, True.intro⟩, step237954⟩, True.intro⟩, step237955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93110 : Forces 13 101 10 [2,1,0,8,0,7,9,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156062
  decide +kernel

theorem step237956 : Forces 13 101 12 [2,1,0,8,0,7,0,9,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237957 : Forces 13 101 12 [2,1,11,8,0,7,0,9,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step237958 : Forces 13 101 12 [2,1,0,8,11,7,0,9,5,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step333312 : Forces 13 101 13 [2,1,0,8,0,7,11,9,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333313 : Forces 13 101 13 [2,1,12,8,0,7,11,9,5,0,6,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step333314 : Forces 13 101 13 [2,1,0,8,12,7,11,9,5,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step333315 : Forces 13 101 13 [2,1,0,8,0,7,11,9,5,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step237959 : Forces 13 101 12 [2,1,0,8,0,7,11,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step333312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333313⟩, True.intro⟩, step333314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237960 : Forces 13 101 12 [2,1,0,8,0,7,0,9,5,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156063 : Forces 13 101 11 [2,1,0,8,0,7,0,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step237956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237957⟩, True.intro⟩, step237958⟩, True.intro⟩, step237959⟩, True.intro⟩, True.intro⟩, step237960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93111 : Forces 13 101 10 [2,1,0,8,0,7,0,9,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156063
  decide +kernel

theorem step93112 : Forces 13 101 10 [2,1,0,8,0,7,0,0,5,9,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step45153 : Forces 13 101 9 [2,1,0,8,0,7,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step93107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93108⟩, True.intro⟩, step93109⟩, True.intro⟩, step93110⟩, step93111⟩, True.intro⟩, step93112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93113 : Forces 13 101 10 [2,1,0,0,8,7,0,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step93114 : Forces 13 101 10 [2,1,9,0,8,7,0,0,5,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237961 : Forces 13 101 12 [2,1,0,9,8,7,0,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step237962 : Forces 13 101 12 [2,1,11,9,8,7,0,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step333316 : Forces 13 101 13 [2,1,0,9,8,7,11,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333317 : Forces 13 101 13 [2,1,12,9,8,7,11,0,5,0,6,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step333318 : Forces 13 101 13 [2,1,0,9,8,7,11,12,5,0,6,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step333319 : Forces 13 101 13 [2,1,0,9,8,7,11,0,5,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step237963 : Forces 13 101 12 [2,1,0,9,8,7,11,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333318⟩, True.intro⟩, step333319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237964 : Forces 13 101 12 [2,1,0,9,8,7,0,11,5,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0xc98a48c520b94730939441c834618830c2),(555,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step237965 : Forces 13 101 12 [2,1,0,9,8,7,0,0,5,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step156064 : Forces 13 101 11 [2,1,0,9,8,7,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step237961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237963⟩, step237964⟩, True.intro⟩, step237965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93115 : Forces 13 101 10 [2,1,0,9,8,7,0,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156064
  decide +kernel

theorem step237966 : Forces 13 101 12 [2,1,0,0,8,7,9,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step237967 : Forces 13 101 12 [2,1,11,0,8,7,9,0,5,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step333320 : Forces 13 101 13 [2,1,0,11,8,7,9,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333321 : Forces 13 101 13 [2,1,12,11,8,7,9,0,5,0,6,4] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step333322 : Forces 13 101 13 [2,1,0,11,8,7,9,12,5,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step395968 : Forces 13 101 14 [2,1,0,11,8,7,9,0,5,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step395969 : Forces 13 101 14 [2,1,13,11,8,7,9,0,5,12,6,4] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step395970 : Forces 13 101 14 [2,1,0,11,8,7,9,13,5,12,6,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step333323 : Forces 13 101 13 [2,1,0,11,8,7,9,0,5,12,6,4] [] Required := by
  refine splitGap ?_ step395968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237968 : Forces 13 101 12 [2,1,0,11,8,7,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333322⟩, True.intro⟩, step333323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237969 : Forces 13 101 12 [2,1,0,0,8,7,9,11,5,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step237970 : Forces 13 101 12 [2,1,0,0,8,7,9,0,5,11,6,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step156065 : Forces 13 101 11 [2,1,0,0,8,7,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step237966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237967⟩, step237968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237969⟩, True.intro⟩, step237970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93116 : Forces 13 101 10 [2,1,0,0,8,7,9,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156065
  decide +kernel

theorem step237971 : Forces 13 101 12 [2,1,0,0,8,7,0,9,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step237972 : Forces 13 101 12 [2,1,11,0,8,7,0,9,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step237973 : Forces 13 101 12 [2,1,0,11,8,7,0,9,5,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step333324 : Forces 13 101 13 [2,1,0,0,8,7,11,9,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step333325 : Forces 13 101 13 [2,1,12,0,8,7,11,9,5,0,6,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step333326 : Forces 13 101 13 [2,1,0,12,8,7,11,9,5,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step333327 : Forces 13 101 13 [2,1,0,0,8,7,11,9,5,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step237974 : Forces 13 101 12 [2,1,0,0,8,7,11,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step333324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333325⟩, step333326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237975 : Forces 13 101 12 [2,1,0,0,8,7,0,9,5,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step156066 : Forces 13 101 11 [2,1,0,0,8,7,0,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step237971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237972⟩, step237973⟩, True.intro⟩, True.intro⟩, step237974⟩, True.intro⟩, True.intro⟩, step237975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93117 : Forces 13 101 10 [2,1,0,0,8,7,0,9,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156066
  decide +kernel

theorem step93118 : Forces 13 101 10 [2,1,0,0,8,7,0,0,5,9,6,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step45154 : Forces 13 101 9 [2,1,0,0,8,7,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step93113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93114⟩, step93115⟩, True.intro⟩, True.intro⟩, step93116⟩, step93117⟩, True.intro⟩, step93118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93119 : Forces 13 101 10 [2,1,0,0,0,7,8,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step93120 : Forces 13 101 10 [2,1,9,0,0,7,8,0,5,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237976 : Forces 13 101 12 [2,1,0,9,0,7,8,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step237977 : Forces 13 101 12 [2,1,11,9,0,7,8,0,5,0,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step333328 : Forces 13 101 13 [2,1,0,9,11,7,8,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333329 : Forces 13 101 13 [2,1,12,9,11,7,8,0,5,0,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step333330 : Forces 13 101 13 [2,1,0,9,11,7,8,12,5,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step333331 : Forces 13 101 13 [2,1,0,9,11,7,8,0,5,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step237978 : Forces 13 101 12 [2,1,0,9,11,7,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333330⟩, True.intro⟩, step333331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333332 : Forces 13 101 13 [2,1,0,9,0,7,8,11,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333333 : Forces 13 101 13 [2,1,12,9,0,7,8,11,5,0,6,4] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step333334 : Forces 13 101 13 [2,1,0,9,12,7,8,11,5,0,6,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step333335 : Forces 13 101 13 [2,1,0,9,0,7,8,11,5,12,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step237979 : Forces 13 101 12 [2,1,0,9,0,7,8,11,5,0,6,4] [] Required := by
  refine splitGap ?_ step333332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333333⟩, True.intro⟩, step333334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237980 : Forces 13 101 12 [2,1,0,9,0,7,8,0,5,11,6,4] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step156067 : Forces 13 101 11 [2,1,0,9,0,7,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step237976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237977⟩, True.intro⟩, step237978⟩, True.intro⟩, True.intro⟩, step237979⟩, True.intro⟩, step237980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93121 : Forces 13 101 10 [2,1,0,9,0,7,8,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156067
  decide +kernel

theorem step237981 : Forces 13 101 12 [2,1,0,0,9,7,8,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step237982 : Forces 13 101 12 [2,1,11,0,9,7,8,0,5,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step333336 : Forces 13 101 13 [2,1,0,11,9,7,8,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333337 : Forces 13 101 13 [2,1,12,11,9,7,8,0,5,0,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step333338 : Forces 13 101 13 [2,1,0,11,9,7,8,12,5,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step333339 : Forces 13 101 13 [2,1,0,11,9,7,8,0,5,12,6,4] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step237983 : Forces 13 101 12 [2,1,0,11,9,7,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333338⟩, True.intro⟩, step333339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237984 : Forces 13 101 12 [2,1,0,0,9,7,8,11,5,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step237985 : Forces 13 101 12 [2,1,0,0,9,7,8,0,5,11,6,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step156068 : Forces 13 101 11 [2,1,0,0,9,7,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step237981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237982⟩, step237983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237984⟩, True.intro⟩, step237985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93122 : Forces 13 101 10 [2,1,0,0,9,7,8,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156068
  decide +kernel

theorem step93123 : Forces 13 101 10 [2,1,0,0,0,7,8,9,5,0,6,4] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40b51c528c4d134618830c2),(889,p 0x64c524529044d24418820c2),(222,p 0x325a923cd24418820c2),(223,p 0x2c91c318818c2)] ?_
  decide +kernel

theorem step93124 : Forces 13 101 10 [2,1,0,0,0,7,8,0,5,9,6,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step45155 : Forces 13 101 9 [2,1,0,0,0,7,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step93119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93120⟩, step93121⟩, step93122⟩, True.intro⟩, True.intro⟩, step93123⟩, True.intro⟩, step93124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93125 : Forces 13 101 10 [2,1,0,0,0,7,0,8,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93126 : Forces 13 101 10 [2,1,9,0,0,7,0,8,5,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237986 : Forces 13 101 12 [2,1,0,9,0,7,0,8,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237987 : Forces 13 101 12 [2,1,11,9,0,7,0,8,5,0,6,4] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step237988 : Forces 13 101 12 [2,1,0,9,11,7,0,8,5,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step237989 : Forces 13 101 12 [2,1,0,9,0,7,11,8,5,0,6,4] [] Required := by
  refine priced 10003 [(417,p 0x64c5246290294726394834618830c2),(833,p 0x32629229481e314824418820c2)] ?_
  decide +kernel

theorem step237990 : Forces 13 101 12 [2,1,0,9,0,7,0,8,5,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156069 : Forces 13 101 11 [2,1,0,9,0,7,0,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step237986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237987⟩, True.intro⟩, step237988⟩, True.intro⟩, step237989⟩, True.intro⟩, True.intro⟩, step237990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93127 : Forces 13 101 10 [2,1,0,9,0,7,0,8,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156069
  decide +kernel

theorem step237991 : Forces 13 101 12 [2,1,0,0,9,7,0,8,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step237992 : Forces 13 101 12 [2,1,11,0,9,7,0,8,5,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step237993 : Forces 13 101 12 [2,1,0,11,9,7,0,8,5,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step237994 : Forces 13 101 12 [2,1,0,0,9,7,11,8,5,0,6,4] [] Required := by
  refine priced 61 [(2,p 0x326292314814a38f34618828c2),(4,p 0x326292314814a38d2c518828c2),(1,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step237995 : Forces 13 101 12 [2,1,0,0,9,7,0,8,5,11,6,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step156070 : Forces 13 101 11 [2,1,0,0,9,7,0,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step237991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237992⟩, step237993⟩, True.intro⟩, True.intro⟩, step237994⟩, True.intro⟩, True.intro⟩, step237995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93128 : Forces 13 101 10 [2,1,0,0,9,7,0,8,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156070
  decide +kernel

theorem step93129 : Forces 13 101 10 [2,1,0,0,0,7,9,8,5,0,6,4] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40b51c528c4d134618830c2),(889,p 0x64c524529044d24418820c2),(222,p 0x325a923cd24418820c2),(223,p 0x2c91c318818c2)] ?_
  decide +kernel

theorem step93130 : Forces 13 101 10 [2,1,0,0,0,7,0,8,5,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45156 : Forces 13 101 9 [2,1,0,0,0,7,0,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step93125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93126⟩, step93127⟩, step93128⟩, True.intro⟩, step93129⟩, True.intro⟩, True.intro⟩, step93130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45157 : Forces 13 101 9 [2,1,0,0,0,7,0,0,5,8,6,4] [] Required := by
  refine priced 10001 [(484,p 0xba641cc3cf24418820c2),(161,p 0xba241cc3cd24418820c2),(161,p 0xaa241cc3cd24418820c2),(323,p 0xaa241cc3cd24418818c2),(323,p 0xaa239cc3cd24418818c2),(161,p 0x9a239cc3cd1c318818c2),(484,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step19980 : Forces 13 101 8 [2,1,0,0,0,7,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step45151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45152⟩, step45153⟩, step45154⟩, True.intro⟩, step45155⟩, step45156⟩, True.intro⟩, step45157⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
