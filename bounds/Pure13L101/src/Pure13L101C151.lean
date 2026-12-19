import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10941 : Forces 13 101 8 [1,2,0,6,0,0,0,0,5,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca69a239482c518828c2),(1,p 0x1964c5249a689e314824418820c2),(1,p 0x64c5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step10942 : Forces 13 101 8 [1,2,7,6,0,0,0,0,5,0,0,4] [] Required := by
  refine priced 18 [(1,p 0xcb262926534d11ca40a51852882942),(1,p 0x1964c5249a689e3148),(1,p 0x64c5289a279a2948)] ?_
  decide +kernel

theorem step10943 : Forces 13 101 8 [1,2,0,6,7,0,0,0,5,0,0,4] [] Required := by
  refine priced 10003 [(133,p 0xcb262926554c9314418834618830c2),(534,p 0xcb262926554c831439882c518828c2),(400,p 0xcb2629255344731439882c518828c2),(266,p 0x19294a1e318c),(267,p 0x5ca528318c)] ?_
  decide +kernel

theorem step24111 : Forces 13 101 9 [1,2,0,6,0,7,0,0,5,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step24112 : Forces 13 101 9 [1,2,8,6,0,7,0,0,5,0,0,4] [] Required := by
  refine priced 10000 [(400,p 0x65931492aa92730f1ca40c51862882942),(133,p 0xcb2629255320e61e3148),(400,p 0xcb25a925511ce61a3148),(134,p 0xcb25a924d11ce61a3148),(733,p 0x3262944d11ce61a2948),(600,p 0xc94a513447398294a)] ?_
  decide +kernel

theorem step24113 : Forces 13 101 9 [1,2,0,6,8,7,0,0,5,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0x659314932a92730939441c834618830c2),(222,p 0x65931492a990730739439c82c518828c2),(444,p 0x5ca52839ce),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step24114 : Forces 13 101 9 [1,2,0,6,0,7,8,0,5,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24115 : Forces 13 101 9 [1,2,0,6,0,7,0,8,5,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x659314918a41728e626414834618830c2),(83,p 0x659314918a41524e622394834618830c2),(667,p 0x6592d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step24116 : Forces 13 101 9 [1,2,0,6,0,7,0,0,5,8,0,4] [] Required := by
  refine priced 9999 [(217,p 0x64c5a862d265524e622394834618830c2),(218,p 0x64c5a862d265524e622394834518828c2),(435,p 0x64c5a862d255320e61e394824418820c2),(434,p 0x64c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step54036 : Forces 13 101 10 [1,2,0,6,0,7,0,0,5,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54037 : Forces 13 101 10 [1,2,9,6,0,7,0,0,5,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step104945 : Forces 13 101 11 [1,2,0,6,9,7,0,0,5,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step104946 : Forces 13 101 11 [1,2,10,6,9,7,0,0,5,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104947 : Forces 13 101 11 [1,2,0,6,9,7,10,0,5,0,8,4] [] Required := by
  refine priced 33 [(1,p 0xc98a4992d07148309414420834618830c2),(3,p 0x32629254941c420c2c418820c2)] ?_
  decide +kernel

theorem step104948 : Forces 13 101 11 [1,2,0,6,9,7,0,10,5,0,8,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step104949 : Forces 13 101 11 [1,2,0,6,9,7,0,0,5,10,8,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step54038 : Forces 13 101 10 [1,2,0,6,9,7,0,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step104945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104947⟩, step104948⟩, True.intro⟩, step104949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54039 : Forces 13 101 10 [1,2,0,6,0,7,9,0,5,0,8,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step54040 : Forces 13 101 10 [1,2,0,6,0,7,0,9,5,0,8,4] [] Required := by
  refine priced 10002 [(83,p 0x19314918a41728e626414834618830c2),(417,p 0x19314918a41524e622394834618830c2),(167,p 0x19314916a41324e61e314824418820c2),(500,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step54041 : Forces 13 101 10 [1,2,0,6,0,7,0,0,5,9,8,4] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step24117 : Forces 13 101 9 [1,2,0,6,0,7,0,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step54036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54037⟩, True.intro⟩, step54038⟩, True.intro⟩, step54039⟩, step54040⟩, True.intro⟩, step54041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10944 : Forces 13 101 8 [1,2,0,6,0,7,0,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step24111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24112⟩, True.intro⟩, step24113⟩, True.intro⟩, step24114⟩, step24115⟩, True.intro⟩, step24116⟩, step24117⟩, True.intro⟩
  decide +kernel

theorem step10945 : Forces 13 101 8 [1,2,0,6,0,0,7,0,5,0,0,4] [] Required := by
  refine priced 16 [(1,p 0xcb262925ca41c99e39482c518828c2),(1,p 0xcb2629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step10946 : Forces 13 101 8 [1,2,0,6,0,0,0,7,5,0,0,4] [] Required := by
  refine priced 10005 [(219,p 0xcb2629231482a9a2394834618830c2),(601,p 0xcb2629231482a9a239482c518828c2),(164,p 0xcb262922d482699a314824418820c2),(164,p 0x65729492689a294824418820c2),(327,p 0xb5ac318c)] ?_
  decide +kernel

theorem step10947 : Forces 13 101 8 [1,2,0,6,0,0,0,0,5,7,0,4] [] Required := by
  refine priced 10000 [(769,p 0xc98b50c5a4caa99e39482c518828c2),(257,p 0xc98b50c5a4aa689e394824418820c2),(256,p 0xc98b50c5a49a279e314824418820c2),(256,p 0xb5ac79a294a),(513,p 0xb5ac318c)] ?_
  decide +kernel

theorem step24118 : Forces 13 101 9 [1,2,0,6,0,0,0,0,5,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step24119 : Forces 13 101 9 [1,2,8,6,0,0,0,0,5,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step54042 : Forces 13 101 10 [1,2,0,6,8,0,0,0,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step54043 : Forces 13 101 10 [1,2,9,6,8,0,0,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step104950 : Forces 13 101 11 [1,2,0,6,8,9,0,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step104951 : Forces 13 101 11 [1,2,10,6,8,9,0,0,5,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step258177 : Forces 13 101 13 [1,2,0,6,8,9,10,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258178 : Forces 13 101 13 [1,2,12,6,8,9,10,0,5,0,7,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step258179 : Forces 13 101 13 [1,2,0,6,8,9,10,12,5,0,7,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step258180 : Forces 13 101 13 [1,2,0,6,8,9,10,0,5,12,7,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step170617 : Forces 13 101 12 [1,2,0,6,8,9,10,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258179⟩, True.intro⟩, step258180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104952 : Forces 13 101 11 [1,2,0,6,8,9,10,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170617
  decide +kernel

theorem step104953 : Forces 13 101 11 [1,2,0,6,8,9,0,10,5,0,7,4] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520b94730939441c834618830c2),(416,p 0xc98a48c520a92730839439c834618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step104954 : Forces 13 101 11 [1,2,0,6,8,9,0,0,5,10,7,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step54044 : Forces 13 101 10 [1,2,0,6,8,9,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step104950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104952⟩, step104953⟩, True.intro⟩, step104954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104955 : Forces 13 101 11 [1,2,0,6,8,0,9,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step104956 : Forces 13 101 11 [1,2,10,6,8,0,9,0,5,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step258181 : Forces 13 101 13 [1,2,0,6,8,10,9,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258182 : Forces 13 101 13 [1,2,12,6,8,10,9,0,5,0,7,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step258183 : Forces 13 101 13 [1,2,0,6,8,10,9,12,5,0,7,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step258184 : Forces 13 101 13 [1,2,0,6,8,10,9,0,5,12,7,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step170618 : Forces 13 101 12 [1,2,0,6,8,10,9,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258183⟩, True.intro⟩, step258184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104957 : Forces 13 101 11 [1,2,0,6,8,10,9,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170618
  decide +kernel

theorem step104958 : Forces 13 101 11 [1,2,0,6,8,0,9,10,5,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step104959 : Forces 13 101 11 [1,2,0,6,8,0,9,0,5,10,7,4] [] Required := by
  refine priced 10001 [(556,p 0x32520e4c831439882c518828c2),(555,p 0x2e4a0e44731439882c518828c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step54045 : Forces 13 101 10 [1,2,0,6,8,0,9,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step104955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104956⟩, True.intro⟩, True.intro⟩, step104957⟩, True.intro⟩, step104958⟩, True.intro⟩, step104959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54046 : Forces 13 101 10 [1,2,0,6,8,0,0,9,5,0,7,4] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step54047 : Forces 13 101 10 [1,2,0,6,8,0,0,0,5,9,7,4] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step24120 : Forces 13 101 9 [1,2,0,6,8,0,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step54042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54043⟩, True.intro⟩, True.intro⟩, step54044⟩, step54045⟩, step54046⟩, True.intro⟩, step54047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54048 : Forces 13 101 10 [1,2,0,6,0,8,0,0,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54049 : Forces 13 101 10 [1,2,9,6,0,8,0,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step104960 : Forces 13 101 11 [1,2,0,6,9,8,0,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step104961 : Forces 13 101 11 [1,2,10,6,9,8,0,0,5,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step258185 : Forces 13 101 13 [1,2,0,6,9,8,10,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258186 : Forces 13 101 13 [1,2,12,6,9,8,10,0,5,0,7,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step258187 : Forces 13 101 13 [1,2,0,6,9,8,10,12,5,0,7,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step258188 : Forces 13 101 13 [1,2,0,6,9,8,10,0,5,12,7,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step170619 : Forces 13 101 12 [1,2,0,6,9,8,10,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258187⟩, True.intro⟩, step258188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104962 : Forces 13 101 11 [1,2,0,6,9,8,10,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170619
  decide +kernel

theorem step104963 : Forces 13 101 11 [1,2,0,6,9,8,0,10,5,0,7,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step104964 : Forces 13 101 11 [1,2,0,6,9,8,0,0,5,10,7,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step54050 : Forces 13 101 10 [1,2,0,6,9,8,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step104960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104962⟩, step104963⟩, True.intro⟩, step104964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104965 : Forces 13 101 11 [1,2,0,6,0,8,9,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step104966 : Forces 13 101 11 [1,2,10,6,0,8,9,0,5,0,7,4] [] Required := by
  refine priced 25 [(1,p 0xc98a495250712830f1ca40c51852882942),(3,p 0x193149264a0e21061e3148),(3,p 0x4210)] ?_
  decide +kernel

theorem step258189 : Forces 13 101 13 [1,2,0,6,10,8,9,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258190 : Forces 13 101 13 [1,2,12,6,10,8,9,0,5,0,7,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step258191 : Forces 13 101 13 [1,2,0,6,10,8,9,12,5,0,7,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step258192 : Forces 13 101 13 [1,2,0,6,10,8,9,0,5,12,7,4] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step170620 : Forces 13 101 12 [1,2,0,6,10,8,9,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258191⟩, True.intro⟩, step258192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104967 : Forces 13 101 11 [1,2,0,6,10,8,9,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170620
  decide +kernel

theorem step258193 : Forces 13 101 13 [1,2,0,6,0,8,9,10,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258194 : Forces 13 101 13 [1,2,12,6,0,8,9,10,5,0,7,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step258195 : Forces 13 101 13 [1,2,0,6,12,8,9,10,5,0,7,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step258196 : Forces 13 101 13 [1,2,0,6,0,8,9,10,5,12,7,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step170621 : Forces 13 101 12 [1,2,0,6,0,8,9,10,5,0,7,4] [] Required := by
  refine splitGap ?_ step258193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258194⟩, True.intro⟩, step258195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104968 : Forces 13 101 11 [1,2,0,6,0,8,9,10,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170621
  decide +kernel

theorem step104969 : Forces 13 101 11 [1,2,0,6,0,8,9,0,5,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step54051 : Forces 13 101 10 [1,2,0,6,0,8,9,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step104965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104966⟩, True.intro⟩, step104967⟩, True.intro⟩, True.intro⟩, step104968⟩, True.intro⟩, step104969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104970 : Forces 13 101 11 [1,2,0,6,0,8,0,9,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104971 : Forces 13 101 11 [1,2,10,6,0,8,0,9,5,0,7,4] [] Required := by
  refine priced 8 [(1,p 0xc98a48b520992730f18a40a51852882942),(1,p 0x39ce)] ?_
  decide +kernel

theorem step104972 : Forces 13 101 11 [1,2,0,6,10,8,0,9,5,0,7,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step258197 : Forces 13 101 13 [1,2,0,6,0,8,10,9,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258198 : Forces 13 101 13 [1,2,12,6,0,8,10,9,5,0,7,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step258199 : Forces 13 101 13 [1,2,0,6,12,8,10,9,5,0,7,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step258200 : Forces 13 101 13 [1,2,0,6,0,8,10,9,5,12,7,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step170622 : Forces 13 101 12 [1,2,0,6,0,8,10,9,5,0,7,4] [] Required := by
  refine splitGap ?_ step258197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258198⟩, True.intro⟩, step258199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104973 : Forces 13 101 11 [1,2,0,6,0,8,10,9,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170622
  decide +kernel

theorem step104974 : Forces 13 101 11 [1,2,0,6,0,8,0,9,5,10,7,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step54052 : Forces 13 101 10 [1,2,0,6,0,8,0,9,5,0,7,4] [] Required := by
  refine splitGap ?_ step104970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104971⟩, True.intro⟩, step104972⟩, True.intro⟩, step104973⟩, True.intro⟩, True.intro⟩, step104974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54053 : Forces 13 101 10 [1,2,0,6,0,8,0,0,5,9,7,4] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step24121 : Forces 13 101 9 [1,2,0,6,0,8,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step54048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54049⟩, True.intro⟩, step54050⟩, True.intro⟩, step54051⟩, step54052⟩, True.intro⟩, step54053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54054 : Forces 13 101 10 [1,2,0,6,0,0,8,0,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step54055 : Forces 13 101 10 [1,2,9,6,0,0,8,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step104975 : Forces 13 101 11 [1,2,0,6,9,0,8,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step104976 : Forces 13 101 11 [1,2,10,6,9,0,8,0,5,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step258201 : Forces 13 101 13 [1,2,0,6,9,10,8,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258202 : Forces 13 101 13 [1,2,12,6,9,10,8,0,5,0,7,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step258203 : Forces 13 101 13 [1,2,0,6,9,10,8,12,5,0,7,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step258204 : Forces 13 101 13 [1,2,0,6,9,10,8,0,5,12,7,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step170623 : Forces 13 101 12 [1,2,0,6,9,10,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258203⟩, True.intro⟩, step258204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104977 : Forces 13 101 11 [1,2,0,6,9,10,8,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170623
  decide +kernel

theorem step104978 : Forces 13 101 11 [1,2,0,6,9,0,8,10,5,0,7,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step104979 : Forces 13 101 11 [1,2,0,6,9,0,8,0,5,10,7,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step54056 : Forces 13 101 10 [1,2,0,6,9,0,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step104975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104976⟩, True.intro⟩, True.intro⟩, step104977⟩, True.intro⟩, step104978⟩, True.intro⟩, step104979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104980 : Forces 13 101 11 [1,2,0,6,0,9,8,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step104981 : Forces 13 101 11 [1,2,10,6,0,9,8,0,5,0,7,4] [] Required := by
  refine priced 25 [(1,p 0xc98a495250712830f1ca40c51852882942),(3,p 0x193149264a0e21061e3148),(3,p 0x4210)] ?_
  decide +kernel

theorem step258205 : Forces 13 101 13 [1,2,0,6,10,9,8,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258206 : Forces 13 101 13 [1,2,12,6,10,9,8,0,5,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step258207 : Forces 13 101 13 [1,2,0,6,10,9,8,12,5,0,7,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step258208 : Forces 13 101 13 [1,2,0,6,10,9,8,0,5,12,7,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step170624 : Forces 13 101 12 [1,2,0,6,10,9,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step258205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258207⟩, True.intro⟩, step258208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104982 : Forces 13 101 11 [1,2,0,6,10,9,8,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170624
  decide +kernel

theorem step258209 : Forces 13 101 13 [1,2,0,6,0,9,8,10,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258210 : Forces 13 101 13 [1,2,12,6,0,9,8,10,5,0,7,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step258211 : Forces 13 101 13 [1,2,0,6,12,9,8,10,5,0,7,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step258212 : Forces 13 101 13 [1,2,0,6,0,9,8,10,5,12,7,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step170625 : Forces 13 101 12 [1,2,0,6,0,9,8,10,5,0,7,4] [] Required := by
  refine splitGap ?_ step258209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258210⟩, True.intro⟩, step258211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104983 : Forces 13 101 11 [1,2,0,6,0,9,8,10,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170625
  decide +kernel

theorem step104984 : Forces 13 101 11 [1,2,0,6,0,9,8,0,5,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step54057 : Forces 13 101 10 [1,2,0,6,0,9,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step104980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104981⟩, True.intro⟩, step104982⟩, True.intro⟩, True.intro⟩, step104983⟩, True.intro⟩, step104984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104985 : Forces 13 101 11 [1,2,0,6,0,0,8,9,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step104986 : Forces 13 101 11 [1,2,10,6,0,0,8,9,5,0,7,4] [] Required := by
  refine priced 5 [(1,p 0x64b52479a2948),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step104987 : Forces 13 101 11 [1,2,0,6,10,0,8,9,5,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step258213 : Forces 13 101 13 [1,2,0,6,0,10,8,9,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258214 : Forces 13 101 13 [1,2,12,6,0,10,8,9,5,0,7,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step258215 : Forces 13 101 13 [1,2,0,6,12,10,8,9,5,0,7,4] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step258216 : Forces 13 101 13 [1,2,0,6,0,10,8,9,5,12,7,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step170626 : Forces 13 101 12 [1,2,0,6,0,10,8,9,5,0,7,4] [] Required := by
  refine splitGap ?_ step258213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258214⟩, True.intro⟩, step258215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104988 : Forces 13 101 11 [1,2,0,6,0,10,8,9,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170626
  decide +kernel

theorem step104989 : Forces 13 101 11 [1,2,0,6,0,0,8,9,5,10,7,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step54058 : Forces 13 101 10 [1,2,0,6,0,0,8,9,5,0,7,4] [] Required := by
  refine splitGap ?_ step104985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104986⟩, True.intro⟩, step104987⟩, step104988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54059 : Forces 13 101 10 [1,2,0,6,0,0,8,0,5,9,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c89e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step24122 : Forces 13 101 9 [1,2,0,6,0,0,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step54054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54055⟩, True.intro⟩, step54056⟩, step54057⟩, True.intro⟩, step54058⟩, True.intro⟩, step54059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54060 : Forces 13 101 10 [1,2,0,6,0,0,0,8,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step54061 : Forces 13 101 10 [1,2,9,6,0,0,0,8,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step54062 : Forces 13 101 10 [1,2,0,6,9,0,0,8,5,0,7,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step104990 : Forces 13 101 11 [1,2,0,6,0,9,0,8,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104991 : Forces 13 101 11 [1,2,10,6,0,9,0,8,5,0,7,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step104992 : Forces 13 101 11 [1,2,0,6,10,9,0,8,5,0,7,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step258217 : Forces 13 101 13 [1,2,0,6,0,9,10,8,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258218 : Forces 13 101 13 [1,2,12,6,0,9,10,8,5,0,7,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step258219 : Forces 13 101 13 [1,2,0,6,12,9,10,8,5,0,7,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step258220 : Forces 13 101 13 [1,2,0,6,0,9,10,8,5,12,7,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step170627 : Forces 13 101 12 [1,2,0,6,0,9,10,8,5,0,7,4] [] Required := by
  refine splitGap ?_ step258217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258218⟩, True.intro⟩, step258219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104993 : Forces 13 101 11 [1,2,0,6,0,9,10,8,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170627
  decide +kernel

theorem step104994 : Forces 13 101 11 [1,2,0,6,0,9,0,8,5,10,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54063 : Forces 13 101 10 [1,2,0,6,0,9,0,8,5,0,7,4] [] Required := by
  refine splitGap ?_ step104990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104991⟩, True.intro⟩, step104992⟩, True.intro⟩, step104993⟩, True.intro⟩, True.intro⟩, step104994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104995 : Forces 13 101 11 [1,2,0,6,0,0,9,8,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step104996 : Forces 13 101 11 [1,2,10,6,0,0,9,8,5,0,7,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step104997 : Forces 13 101 11 [1,2,0,6,10,0,9,8,5,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step258221 : Forces 13 101 13 [1,2,0,6,0,10,9,8,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258222 : Forces 13 101 13 [1,2,12,6,0,10,9,8,5,0,7,4] [] Required := by
  refine priced 4 [(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step258223 : Forces 13 101 13 [1,2,0,6,12,10,9,8,5,0,7,4] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step258224 : Forces 13 101 13 [1,2,0,6,0,10,9,8,5,12,7,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step170628 : Forces 13 101 12 [1,2,0,6,0,10,9,8,5,0,7,4] [] Required := by
  refine splitGap ?_ step258221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258222⟩, True.intro⟩, step258223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104998 : Forces 13 101 11 [1,2,0,6,0,10,9,8,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170628
  decide +kernel

theorem step104999 : Forces 13 101 11 [1,2,0,6,0,0,9,8,5,10,7,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step54064 : Forces 13 101 10 [1,2,0,6,0,0,9,8,5,0,7,4] [] Required := by
  refine splitGap ?_ step104995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104996⟩, True.intro⟩, step104997⟩, step104998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54065 : Forces 13 101 10 [1,2,0,6,0,0,0,8,5,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step24123 : Forces 13 101 9 [1,2,0,6,0,0,0,8,5,0,7,4] [] Required := by
  refine splitGap ?_ step54060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54061⟩, True.intro⟩, step54062⟩, step54063⟩, step54064⟩, True.intro⟩, True.intro⟩, step54065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24124 : Forces 13 101 9 [1,2,0,6,0,0,0,0,5,8,7,4] [] Required := by
  refine priced 9998 [(370,p 0xba689e39482c518828c2),(741,p 0xba689e314824418820c2),(370,p 0xba679e314824418820c2),(1112,p 0x79a294a)] ?_
  decide +kernel

theorem step10948 : Forces 13 101 8 [1,2,0,6,0,0,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step24118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24119⟩, True.intro⟩, step24120⟩, step24121⟩, step24122⟩, step24123⟩, True.intro⟩, step24124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4340 : Forces 13 101 7 [1,2,0,6,0,0,0,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step10941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10942⟩, True.intro⟩, step10943⟩, step10944⟩, step10945⟩, step10946⟩, True.intro⟩, step10947⟩, step10948⟩, True.intro⟩
  decide +kernel

theorem step10949 : Forces 13 101 8 [1,2,0,0,6,0,0,0,5,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step10950 : Forces 13 101 8 [1,2,7,0,6,0,0,0,5,0,0,4] [] Required := by
  refine priced 10000 [(278,p 0xcb262925d34c831468a41852082902),(555,p 0xcb262925534c831468a41852082902),(278,p 0xcb2629255344731468a41852082902),(278,p 0x65729492279a318a),(1111,p 0x64a52889e318c)] ?_
  decide +kernel

theorem step10951 : Forces 13 101 8 [1,2,0,7,6,0,0,0,5,0,0,4] [] Required := by
  refine priced 10003 [(133,p 0xcb262926554c9314418834618830c2),(534,p 0xcb262926554c831439882c518828c2),(400,p 0xcb2629255344731439882c518828c2),(266,p 0x19294a1e318c),(267,p 0x5ca528318c)] ?_
  decide +kernel

theorem step24125 : Forces 13 101 9 [1,2,0,0,6,7,0,0,5,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step24126 : Forces 13 101 9 [1,2,8,0,6,7,0,0,5,0,0,4] [] Required := by
  refine priced 10003 [(725,p 0x65931492ea92730939478c41862083102),(289,p 0x32b94a4933c73982908),(580,p 0x195ca52499e39cc),(290,p 0x65729492239ce)] ?_
  decide +kernel

theorem step24127 : Forces 13 101 9 [1,2,0,8,6,7,0,0,5,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0x659314932a92730939441c834618830c2),(222,p 0x65931492a990730739439c82c518828c2),(444,p 0x5ca52839ce),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step54066 : Forces 13 101 10 [1,2,0,0,6,7,8,0,5,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step54067 : Forces 13 101 10 [1,2,9,0,6,7,8,0,5,0,0,4] [] Required := by
  refine priced 9997 [(526,p 0x32c98a4992d0714830941478e41872083902),(527,p 0xcae52924c841c2108),(1052,p 0x32a94a4884202108)] ?_
  decide +kernel

theorem step54068 : Forces 13 101 10 [1,2,0,9,6,7,8,0,5,0,0,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step54069 : Forces 13 101 10 [1,2,0,0,6,7,8,9,5,0,0,4] [] Required := by
  refine priced 10000 [(294,p 0xcb26292314814a38f34518828c2),(294,p 0x659314916a40f2c518828c2),(294,p 0x659314916a40d2c518828c2),(589,p 0x32c94a48b1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step105000 : Forces 13 101 11 [1,2,0,0,6,7,8,0,5,9,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step105001 : Forces 13 101 11 [1,2,10,0,6,7,8,0,5,9,0,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step105002 : Forces 13 101 11 [1,2,0,10,6,7,8,0,5,9,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105003 : Forces 13 101 11 [1,2,0,0,6,7,8,10,5,9,0,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step105004 : Forces 13 101 11 [1,2,0,0,6,7,8,0,5,9,10,4] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step54070 : Forces 13 101 10 [1,2,0,0,6,7,8,0,5,9,0,4] [] Required := by
  refine splitGap ?_ step105000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105001⟩, step105002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105003⟩, True.intro⟩, True.intro⟩, step105004⟩, True.intro⟩
  decide +kernel

theorem step54071 : Forces 13 101 10 [1,2,0,0,6,7,8,0,5,0,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step24128 : Forces 13 101 9 [1,2,0,0,6,7,8,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step54066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54067⟩, step54068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54069⟩, True.intro⟩, step54070⟩, step54071⟩, True.intro⟩
  decide +kernel

theorem step24129 : Forces 13 101 9 [1,2,0,0,6,7,0,8,5,0,0,4] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step24130 : Forces 13 101 9 [1,2,0,0,6,7,0,0,5,8,0,4] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step54072 : Forces 13 101 10 [1,2,0,0,6,7,0,0,5,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step54073 : Forces 13 101 10 [1,2,9,0,6,7,0,0,5,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step54074 : Forces 13 101 10 [1,2,0,9,6,7,0,0,5,0,8,4] [] Required := by
  refine priced 9997 [(833,p 0x19314932a92730939439c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step105005 : Forces 13 101 11 [1,2,0,0,6,7,9,0,5,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step105006 : Forces 13 101 11 [1,2,10,0,6,7,9,0,5,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105007 : Forces 13 101 11 [1,2,0,10,6,7,9,0,5,0,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step105008 : Forces 13 101 11 [1,2,0,0,6,7,9,10,5,0,8,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step105009 : Forces 13 101 11 [1,2,0,0,6,7,9,0,5,10,8,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step54075 : Forces 13 101 10 [1,2,0,0,6,7,9,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step105005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105006⟩, step105007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105008⟩, True.intro⟩, step105009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54076 : Forces 13 101 10 [1,2,0,0,6,7,0,9,5,0,8,4] [] Required := by
  refine priced 10000 [(333,p 0x19314918a41524e612728d34618830c2),(667,p 0x19314918a41524e612728d2c518828c2)] ?_
  decide +kernel

theorem step105010 : Forces 13 101 11 [1,2,0,0,6,7,0,0,5,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step105011 : Forces 13 101 11 [1,2,10,0,6,7,0,0,5,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step170629 : Forces 13 101 12 [1,2,0,10,6,7,0,0,5,9,8,4] [11] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step170630 : Forces 13 101 12 [1,2,11,10,6,7,0,0,5,9,8,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step170631 : Forces 13 101 12 [1,2,0,10,6,7,11,0,5,9,8,4] [] Required := by
  refine priced 3 [(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step170632 : Forces 13 101 12 [1,2,0,10,6,7,0,11,5,9,8,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step105012 : Forces 13 101 11 [1,2,0,10,6,7,0,0,5,9,8,4] [] Required := by
  refine splitGap ?_ step170629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170631⟩, step170632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105013 : Forces 13 101 11 [1,2,0,0,6,7,10,0,5,9,8,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step105014 : Forces 13 101 11 [1,2,0,0,6,7,0,10,5,9,8,4] [] Required := by
  refine priced 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step54077 : Forces 13 101 10 [1,2,0,0,6,7,0,0,5,9,8,4] [] Required := by
  refine splitGap ?_ step105010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105011⟩, step105012⟩, True.intro⟩, True.intro⟩, step105013⟩, step105014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24131 : Forces 13 101 9 [1,2,0,0,6,7,0,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step54072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54073⟩, step54074⟩, True.intro⟩, True.intro⟩, step54075⟩, step54076⟩, True.intro⟩, step54077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10952 : Forces 13 101 8 [1,2,0,0,6,7,0,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step24125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24126⟩, step24127⟩, True.intro⟩, True.intro⟩, step24128⟩, step24129⟩, True.intro⟩, step24130⟩, step24131⟩, True.intro⟩
  decide +kernel

end Pure13L101
