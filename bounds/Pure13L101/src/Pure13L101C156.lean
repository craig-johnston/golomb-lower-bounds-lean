import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24216 : Forces 13 101 9 [1,2,0,0,7,0,0,0,5,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step24217 : Forces 13 101 9 [1,2,8,0,7,0,0,0,5,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step54264 : Forces 13 101 10 [1,2,0,8,7,0,0,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step54265 : Forces 13 101 10 [1,2,9,8,7,0,0,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step170729 : Forces 13 101 12 [1,2,0,8,7,9,0,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step170730 : Forces 13 101 12 [1,2,11,8,7,9,0,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step258372 : Forces 13 101 13 [1,2,0,8,7,9,11,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258373 : Forces 13 101 13 [1,2,12,8,7,9,11,0,5,0,6,4] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step350942 : Forces 13 101 14 [1,2,0,8,7,9,11,12,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350943 : Forces 13 101 14 [1,2,13,8,7,9,11,12,5,0,6,4] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step350944 : Forces 13 101 14 [1,2,0,8,7,9,11,12,5,13,6,4] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step258374 : Forces 13 101 13 [1,2,0,8,7,9,11,12,5,0,6,4] [] Required := by
  refine splitGap ?_ step350942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258375 : Forces 13 101 13 [1,2,0,8,7,9,11,0,5,12,6,4] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step170731 : Forces 13 101 12 [1,2,0,8,7,9,11,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258374⟩, True.intro⟩, step258375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170732 : Forces 13 101 12 [1,2,0,8,7,9,0,11,5,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step170733 : Forces 13 101 12 [1,2,0,8,7,9,0,0,5,11,6,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step105236 : Forces 13 101 11 [1,2,0,8,7,9,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170731⟩, step170732⟩, True.intro⟩, step170733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54266 : Forces 13 101 10 [1,2,0,8,7,9,0,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105236
  decide +kernel

theorem step170734 : Forces 13 101 12 [1,2,0,8,7,0,9,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step170735 : Forces 13 101 12 [1,2,11,8,7,0,9,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step258376 : Forces 13 101 13 [1,2,0,8,7,11,9,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258377 : Forces 13 101 13 [1,2,12,8,7,11,9,0,5,0,6,4] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step258378 : Forces 13 101 13 [1,2,0,8,7,11,9,12,5,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step258379 : Forces 13 101 13 [1,2,0,8,7,11,9,0,5,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step170736 : Forces 13 101 12 [1,2,0,8,7,11,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258378⟩, True.intro⟩, step258379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170737 : Forces 13 101 12 [1,2,0,8,7,0,9,11,5,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step258380 : Forces 13 101 13 [1,2,0,8,7,0,9,0,5,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step258381 : Forces 13 101 13 [1,2,12,8,7,0,9,0,5,11,6,4] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step258382 : Forces 13 101 13 [1,2,0,8,7,12,9,0,5,11,6,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step258383 : Forces 13 101 13 [1,2,0,8,7,0,9,12,5,11,6,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step170738 : Forces 13 101 12 [1,2,0,8,7,0,9,0,5,11,6,4] [] Required := by
  refine splitGap ?_ step258380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258381⟩, True.intro⟩, True.intro⟩, step258382⟩, True.intro⟩, step258383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105237 : Forces 13 101 11 [1,2,0,8,7,0,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170735⟩, True.intro⟩, True.intro⟩, step170736⟩, True.intro⟩, step170737⟩, True.intro⟩, step170738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54267 : Forces 13 101 10 [1,2,0,8,7,0,9,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105237
  decide +kernel

theorem step54268 : Forces 13 101 10 [1,2,0,8,7,0,0,9,5,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step54269 : Forces 13 101 10 [1,2,0,8,7,0,0,0,5,9,6,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step24218 : Forces 13 101 9 [1,2,0,8,7,0,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step54264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54265⟩, True.intro⟩, True.intro⟩, step54266⟩, step54267⟩, step54268⟩, True.intro⟩, step54269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54270 : Forces 13 101 10 [1,2,0,0,7,8,0,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step54271 : Forces 13 101 10 [1,2,9,0,7,8,0,0,5,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step170739 : Forces 13 101 12 [1,2,0,9,7,8,0,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step170740 : Forces 13 101 12 [1,2,11,9,7,8,0,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step258384 : Forces 13 101 13 [1,2,0,9,7,8,11,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258385 : Forces 13 101 13 [1,2,12,9,7,8,11,0,5,0,6,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step350945 : Forces 13 101 14 [1,2,0,9,7,8,11,12,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350946 : Forces 13 101 14 [1,2,13,9,7,8,11,12,5,0,6,4] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step350947 : Forces 13 101 14 [1,2,0,9,7,8,11,12,5,13,6,4] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step258386 : Forces 13 101 13 [1,2,0,9,7,8,11,12,5,0,6,4] [] Required := by
  refine splitGap ?_ step350945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350948 : Forces 13 101 14 [1,2,0,9,7,8,11,0,5,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step350949 : Forces 13 101 14 [1,2,13,9,7,8,11,0,5,12,6,4] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step350950 : Forces 13 101 14 [1,2,0,9,7,8,11,13,5,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step258387 : Forces 13 101 13 [1,2,0,9,7,8,11,0,5,12,6,4] [] Required := by
  refine splitGap ?_ step350948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170741 : Forces 13 101 12 [1,2,0,9,7,8,11,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258386⟩, True.intro⟩, step258387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170742 : Forces 13 101 12 [1,2,0,9,7,8,0,11,5,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step170743 : Forces 13 101 12 [1,2,0,9,7,8,0,0,5,11,6,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step105238 : Forces 13 101 11 [1,2,0,9,7,8,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170741⟩, step170742⟩, True.intro⟩, step170743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54272 : Forces 13 101 10 [1,2,0,9,7,8,0,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105238
  decide +kernel

theorem step170744 : Forces 13 101 12 [1,2,0,0,7,8,9,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step258388 : Forces 13 101 13 [1,2,11,0,7,8,9,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step258389 : Forces 13 101 13 [1,2,11,12,7,8,9,0,5,0,6,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step258390 : Forces 13 101 13 [1,2,11,0,7,8,9,12,5,0,6,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step258391 : Forces 13 101 13 [1,2,11,0,7,8,9,0,5,12,6,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step170745 : Forces 13 101 12 [1,2,11,0,7,8,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step258389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258390⟩, True.intro⟩, step258391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258392 : Forces 13 101 13 [1,2,0,11,7,8,9,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258393 : Forces 13 101 13 [1,2,12,11,7,8,9,0,5,0,6,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step258394 : Forces 13 101 13 [1,2,0,11,7,8,9,12,5,0,6,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step258395 : Forces 13 101 13 [1,2,0,11,7,8,9,0,5,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step170746 : Forces 13 101 12 [1,2,0,11,7,8,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258394⟩, True.intro⟩, step258395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258396 : Forces 13 101 13 [1,2,0,0,7,8,9,11,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step258397 : Forces 13 101 13 [1,2,12,0,7,8,9,11,5,0,6,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step258398 : Forces 13 101 13 [1,2,0,12,7,8,9,11,5,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step258399 : Forces 13 101 13 [1,2,0,0,7,8,9,11,5,12,6,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step170747 : Forces 13 101 12 [1,2,0,0,7,8,9,11,5,0,6,4] [] Required := by
  refine splitGap ?_ step258396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258397⟩, step258398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170748 : Forces 13 101 12 [1,2,0,0,7,8,9,0,5,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step105239 : Forces 13 101 11 [1,2,0,0,7,8,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170745⟩, step170746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170747⟩, True.intro⟩, step170748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54273 : Forces 13 101 10 [1,2,0,0,7,8,9,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105239
  decide +kernel

theorem step170749 : Forces 13 101 12 [1,2,0,0,7,8,0,9,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step170750 : Forces 13 101 12 [1,2,11,0,7,8,0,9,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step258400 : Forces 13 101 13 [1,2,0,11,7,8,0,9,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step258401 : Forces 13 101 13 [1,2,12,11,7,8,0,9,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step258402 : Forces 13 101 13 [1,2,0,11,7,8,12,9,5,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step258403 : Forces 13 101 13 [1,2,0,11,7,8,0,9,5,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step170751 : Forces 13 101 12 [1,2,0,11,7,8,0,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step258400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258402⟩, True.intro⟩, True.intro⟩, step258403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258404 : Forces 13 101 13 [1,2,0,0,7,8,11,9,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step258405 : Forces 13 101 13 [1,2,12,0,7,8,11,9,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step258406 : Forces 13 101 13 [1,2,0,12,7,8,11,9,5,0,6,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step258407 : Forces 13 101 13 [1,2,0,0,7,8,11,9,5,12,6,4] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step170752 : Forces 13 101 12 [1,2,0,0,7,8,11,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step258404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258405⟩, step258406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170753 : Forces 13 101 12 [1,2,0,0,7,8,0,9,5,11,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step105240 : Forces 13 101 11 [1,2,0,0,7,8,0,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step170749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170750⟩, step170751⟩, True.intro⟩, True.intro⟩, step170752⟩, True.intro⟩, True.intro⟩, step170753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54274 : Forces 13 101 10 [1,2,0,0,7,8,0,9,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105240
  decide +kernel

theorem step54275 : Forces 13 101 10 [1,2,0,0,7,8,0,0,5,9,6,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step24219 : Forces 13 101 9 [1,2,0,0,7,8,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step54270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54271⟩, step54272⟩, True.intro⟩, True.intro⟩, step54273⟩, step54274⟩, True.intro⟩, step54275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54276 : Forces 13 101 10 [1,2,0,0,7,0,8,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step350951 : Forces 13 101 14 [1,2,9,0,7,0,8,0,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step350952 : Forces 13 101 14 [1,2,9,13,7,0,8,0,5,0,6,4] [] Required := by
  refine priced 10002 [(1667,p 0xc98a49325071e398a),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step404834 : Forces 13 101 15 [1,2,9,0,7,13,8,0,5,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404835 : Forces 13 101 15 [1,2,9,14,7,13,8,0,5,0,6,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step432615 : Forces 13 101 16 [1,2,9,0,7,13,8,14,5,0,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432616 : Forces 13 101 16 [1,2,9,15,7,13,8,14,5,0,6,4] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step432617 : Forces 13 101 16 [1,2,9,0,7,13,8,14,5,15,6,4] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step404836 : Forces 13 101 15 [1,2,9,0,7,13,8,14,5,0,6,4] [] Required := by
  refine splitGap ?_ step432615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404837 : Forces 13 101 15 [1,2,9,0,7,13,8,0,5,14,6,4] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step350953 : Forces 13 101 14 [1,2,9,0,7,13,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step404834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404836⟩, True.intro⟩, step404837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404838 : Forces 13 101 15 [1,2,9,0,7,0,8,13,5,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step404839 : Forces 13 101 15 [1,2,9,14,7,0,8,13,5,0,6,4] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step404840 : Forces 13 101 15 [1,2,9,0,7,14,8,13,5,0,6,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step404841 : Forces 13 101 15 [1,2,9,0,7,0,8,13,5,14,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x3c731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step350954 : Forces 13 101 14 [1,2,9,0,7,0,8,13,5,0,6,4] [] Required := by
  refine splitGap ?_ step404838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404839⟩, True.intro⟩, step404840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350955 : Forces 13 101 14 [1,2,9,0,7,0,8,0,5,13,6,4] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731468a41852082902),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step258408 : Forces 13 101 13 [1,2,9,0,7,0,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step350951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step350952⟩, True.intro⟩, step350953⟩, True.intro⟩, step350954⟩, True.intro⟩, step350955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170754 : Forces 13 101 12 [1,2,9,0,7,0,8,0,5,0,6,4] [] Required := by
  refine advance 0 3 ?_ step258408
  decide +kernel

theorem step105241 : Forces 13 101 11 [1,2,9,0,7,0,8,0,5,0,6,4] [] Required := by
  refine advance 1 3 ?_ step170754
  decide +kernel

theorem step54277 : Forces 13 101 10 [1,2,9,0,7,0,8,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105241
  decide +kernel

theorem step170755 : Forces 13 101 12 [1,2,0,9,7,0,8,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step170756 : Forces 13 101 12 [1,2,11,9,7,0,8,0,5,0,6,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step258409 : Forces 13 101 13 [1,2,0,9,7,11,8,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258410 : Forces 13 101 13 [1,2,12,9,7,11,8,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step350956 : Forces 13 101 14 [1,2,0,9,7,11,8,12,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350957 : Forces 13 101 14 [1,2,13,9,7,11,8,12,5,0,6,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step350958 : Forces 13 101 14 [1,2,0,9,7,11,8,12,5,13,6,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step258411 : Forces 13 101 13 [1,2,0,9,7,11,8,12,5,0,6,4] [] Required := by
  refine splitGap ?_ step350956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258412 : Forces 13 101 13 [1,2,0,9,7,11,8,0,5,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step170757 : Forces 13 101 12 [1,2,0,9,7,11,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258411⟩, True.intro⟩, step258412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170758 : Forces 13 101 12 [1,2,0,9,7,0,8,11,5,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step170759 : Forces 13 101 12 [1,2,0,9,7,0,8,0,5,11,6,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step105242 : Forces 13 101 11 [1,2,0,9,7,0,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170756⟩, True.intro⟩, True.intro⟩, step170757⟩, True.intro⟩, step170758⟩, True.intro⟩, step170759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54278 : Forces 13 101 10 [1,2,0,9,7,0,8,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105242
  decide +kernel

theorem step170760 : Forces 13 101 12 [1,2,0,0,7,9,8,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step258413 : Forces 13 101 13 [1,2,11,0,7,9,8,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step258414 : Forces 13 101 13 [1,2,11,12,7,9,8,0,5,0,6,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step258415 : Forces 13 101 13 [1,2,11,0,7,9,8,12,5,0,6,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step258416 : Forces 13 101 13 [1,2,11,0,7,9,8,0,5,12,6,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step170761 : Forces 13 101 12 [1,2,11,0,7,9,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step258414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258415⟩, True.intro⟩, step258416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258417 : Forces 13 101 13 [1,2,0,11,7,9,8,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258418 : Forces 13 101 13 [1,2,12,11,7,9,8,0,5,0,6,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step258419 : Forces 13 101 13 [1,2,0,11,7,9,8,12,5,0,6,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step258420 : Forces 13 101 13 [1,2,0,11,7,9,8,0,5,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step170762 : Forces 13 101 12 [1,2,0,11,7,9,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258419⟩, True.intro⟩, step258420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170763 : Forces 13 101 12 [1,2,0,0,7,9,8,11,5,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step170764 : Forces 13 101 12 [1,2,0,0,7,9,8,0,5,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step105243 : Forces 13 101 11 [1,2,0,0,7,9,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170761⟩, step170762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170763⟩, True.intro⟩, step170764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54279 : Forces 13 101 10 [1,2,0,0,7,9,8,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105243
  decide +kernel

theorem step170765 : Forces 13 101 12 [1,2,0,0,7,0,8,9,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step170766 : Forces 13 101 12 [1,2,11,0,7,0,8,9,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step170767 : Forces 13 101 12 [1,2,0,11,7,0,8,9,5,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step258421 : Forces 13 101 13 [1,2,0,0,7,11,8,9,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step258422 : Forces 13 101 13 [1,2,12,0,7,11,8,9,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step258423 : Forces 13 101 13 [1,2,0,12,7,11,8,9,5,0,6,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step258424 : Forces 13 101 13 [1,2,0,0,7,11,8,9,5,12,6,4] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step170768 : Forces 13 101 12 [1,2,0,0,7,11,8,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step258421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258422⟩, step258423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170769 : Forces 13 101 12 [1,2,0,0,7,0,8,9,5,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step105244 : Forces 13 101 11 [1,2,0,0,7,0,8,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step170765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170766⟩, step170767⟩, True.intro⟩, step170768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54280 : Forces 13 101 10 [1,2,0,0,7,0,8,9,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105244
  decide +kernel

theorem step54281 : Forces 13 101 10 [1,2,0,0,7,0,8,0,5,9,6,4] [] Required := by
  refine priced 10000 [(3333,p 0x4c841c78c628b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step24220 : Forces 13 101 9 [1,2,0,0,7,0,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step54276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54277⟩, step54278⟩, True.intro⟩, step54279⟩, True.intro⟩, step54280⟩, True.intro⟩, step54281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54282 : Forces 13 101 10 [1,2,0,0,7,0,0,8,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step54283 : Forces 13 101 10 [1,2,9,0,7,0,0,8,5,0,6,4] [] Required := by
  refine priced 10001 [(455,p 0x19314918a4154c831468a41852082902),(454,p 0x19314916a41344731468a41852082902),(1364,p 0x14a5113463142108),(454,p 0x14a50f3463142108)] ?_
  decide +kernel

theorem step54284 : Forces 13 101 10 [1,2,0,9,7,0,0,8,5,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step170770 : Forces 13 101 12 [1,2,0,0,7,9,0,8,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step170771 : Forces 13 101 12 [1,2,11,0,7,9,0,8,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step170772 : Forces 13 101 12 [1,2,0,11,7,9,0,8,5,0,6,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834518828c2),(527,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step258425 : Forces 13 101 13 [1,2,0,0,7,9,11,8,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step449295 : Forces 13 101 18 [1,2,12,0,7,9,11,8,5,0,6,4] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449296 : Forces 13 101 18 [1,2,12,17,7,9,11,8,5,0,6,4] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step449297 : Forces 13 101 18 [1,2,12,0,7,9,11,8,5,17,6,4] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step444631 : Forces 13 101 17 [1,2,12,0,7,9,11,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step449295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432618 : Forces 13 101 16 [1,2,12,0,7,9,11,8,5,0,6,4] [] Required := by
  refine advance 4 6 ?_ step444631
  decide +kernel

theorem step404842 : Forces 13 101 15 [1,2,12,0,7,9,11,8,5,0,6,4] [] Required := by
  refine advance 0 3 ?_ step432618
  decide +kernel

theorem step350959 : Forces 13 101 14 [1,2,12,0,7,9,11,8,5,0,6,4] [] Required := by
  refine advance 1 3 ?_ step404842
  decide +kernel

theorem step258426 : Forces 13 101 13 [1,2,12,0,7,9,11,8,5,0,6,4] [] Required := by
  refine advance 7 9 ?_ step350959
  decide +kernel

theorem step258427 : Forces 13 101 13 [1,2,0,12,7,9,11,8,5,0,6,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step258428 : Forces 13 101 13 [1,2,0,0,7,9,11,8,5,12,6,4] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step170773 : Forces 13 101 12 [1,2,0,0,7,9,11,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step258425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258426⟩, step258427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170774 : Forces 13 101 12 [1,2,0,0,7,9,0,8,5,11,6,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step105245 : Forces 13 101 11 [1,2,0,0,7,9,0,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step170770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170771⟩, step170772⟩, True.intro⟩, True.intro⟩, step170773⟩, True.intro⟩, True.intro⟩, step170774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54285 : Forces 13 101 10 [1,2,0,0,7,9,0,8,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105245
  decide +kernel

theorem step54286 : Forces 13 101 10 [1,2,0,0,7,0,9,8,5,0,6,4] [] Required := by
  refine priced 9999 [(952,p 0x19314918a40a51c992628f2c518828c2),(477,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step54287 : Forces 13 101 10 [1,2,0,0,7,0,0,8,5,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step24221 : Forces 13 101 9 [1,2,0,0,7,0,0,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step54282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54283⟩, step54284⟩, True.intro⟩, step54285⟩, step54286⟩, True.intro⟩, True.intro⟩, step54287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24222 : Forces 13 101 9 [1,2,0,0,7,0,0,0,5,8,6,4] [] Required := by
  refine priced 10000 [(1333,p 0xaa678e628d24418820c2),(667,p 0xaa678e628d1c318818c2)] ?_
  decide +kernel

theorem step10984 : Forces 13 101 8 [1,2,0,0,7,0,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step24216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24217⟩, step24218⟩, True.intro⟩, step24219⟩, step24220⟩, step24221⟩, True.intro⟩, step24222⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
