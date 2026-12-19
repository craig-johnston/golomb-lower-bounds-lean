import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40583 : Forces 13 101 9 [1,0,0,5,0,0,7,0,3,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step145182 : Forces 13 101 11 [1,8,0,5,0,0,7,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step223822 : Forces 13 101 12 [1,8,10,5,0,0,7,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step223823 : Forces 13 101 12 [1,8,10,5,11,0,7,0,3,0,4,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step223824 : Forces 13 101 12 [1,8,10,5,0,11,7,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step223825 : Forces 13 101 12 [1,8,10,5,0,0,7,11,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step223826 : Forces 13 101 12 [1,8,10,5,0,0,7,0,3,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step145183 : Forces 13 101 11 [1,8,10,5,0,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223823⟩, step223824⟩, True.intro⟩, step223825⟩, True.intro⟩, step223826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223827 : Forces 13 101 12 [1,8,0,5,10,0,7,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223828 : Forces 13 101 12 [1,8,11,5,10,0,7,0,3,0,4,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step317219 : Forces 13 101 13 [1,8,0,5,10,11,7,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317220 : Forces 13 101 13 [1,8,12,5,10,11,7,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step317221 : Forces 13 101 13 [1,8,0,5,10,11,7,12,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step317222 : Forces 13 101 13 [1,8,0,5,10,11,7,0,3,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step223829 : Forces 13 101 12 [1,8,0,5,10,11,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317221⟩, True.intro⟩, step317222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317223 : Forces 13 101 13 [1,8,0,5,10,0,7,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step317224 : Forces 13 101 13 [1,8,12,5,10,0,7,11,3,0,4,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step317225 : Forces 13 101 13 [1,8,0,5,10,12,7,11,3,0,4,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step317226 : Forces 13 101 13 [1,8,0,5,10,0,7,11,3,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step223830 : Forces 13 101 12 [1,8,0,5,10,0,7,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317224⟩, True.intro⟩, True.intro⟩, step317225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223831 : Forces 13 101 12 [1,8,0,5,10,0,7,0,3,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step145184 : Forces 13 101 11 [1,8,0,5,10,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223828⟩, True.intro⟩, True.intro⟩, step223829⟩, True.intro⟩, step223830⟩, True.intro⟩, step223831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223832 : Forces 13 101 12 [1,8,0,5,0,10,7,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step317227 : Forces 13 101 13 [1,8,11,5,0,10,7,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step317228 : Forces 13 101 13 [1,8,11,5,12,10,7,0,3,0,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step317229 : Forces 13 101 13 [1,8,11,5,0,10,7,12,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step317230 : Forces 13 101 13 [1,8,11,5,0,10,7,0,3,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step223833 : Forces 13 101 12 [1,8,11,5,0,10,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317228⟩, True.intro⟩, True.intro⟩, step317229⟩, True.intro⟩, step317230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317231 : Forces 13 101 13 [1,8,0,5,11,10,7,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317232 : Forces 13 101 13 [1,8,12,5,11,10,7,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step317233 : Forces 13 101 13 [1,8,0,5,11,10,7,12,3,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step317234 : Forces 13 101 13 [1,8,0,5,11,10,7,0,3,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step223834 : Forces 13 101 12 [1,8,0,5,11,10,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317233⟩, True.intro⟩, step317234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317235 : Forces 13 101 13 [1,8,0,5,0,10,7,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step317236 : Forces 13 101 13 [1,8,12,5,0,10,7,11,3,0,4,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step317237 : Forces 13 101 13 [1,8,0,5,12,10,7,11,3,0,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step317238 : Forces 13 101 13 [1,8,0,5,0,10,7,11,3,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step223835 : Forces 13 101 12 [1,8,0,5,0,10,7,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317236⟩, True.intro⟩, step317237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223836 : Forces 13 101 12 [1,8,0,5,0,10,7,0,3,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step145185 : Forces 13 101 11 [1,8,0,5,0,10,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223833⟩, True.intro⟩, step223834⟩, True.intro⟩, True.intro⟩, step223835⟩, True.intro⟩, step223836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223837 : Forces 13 101 12 [1,8,0,5,0,0,7,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step223838 : Forces 13 101 12 [1,8,11,5,0,0,7,10,3,0,4,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step317239 : Forces 13 101 13 [1,8,0,5,11,0,7,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step317240 : Forces 13 101 13 [1,8,12,5,11,0,7,10,3,0,4,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step317241 : Forces 13 101 13 [1,8,0,5,11,12,7,10,3,0,4,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step317242 : Forces 13 101 13 [1,8,0,5,11,0,7,10,3,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step223839 : Forces 13 101 12 [1,8,0,5,11,0,7,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317240⟩, True.intro⟩, True.intro⟩, step317241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317243 : Forces 13 101 13 [1,8,0,5,0,11,7,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step317244 : Forces 13 101 13 [1,8,12,5,0,11,7,10,3,0,4,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step317245 : Forces 13 101 13 [1,8,0,5,12,11,7,10,3,0,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step317246 : Forces 13 101 13 [1,8,0,5,0,11,7,10,3,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step223840 : Forces 13 101 12 [1,8,0,5,0,11,7,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317244⟩, True.intro⟩, step317245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223841 : Forces 13 101 12 [1,8,0,5,0,0,7,10,3,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step145186 : Forces 13 101 11 [1,8,0,5,0,0,7,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step223837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223838⟩, True.intro⟩, step223839⟩, step223840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145187 : Forces 13 101 11 [1,8,0,5,0,0,7,0,3,10,4,2] [] Required := by
  refine priced 10003 [(571,p 0x64a41c99e39482c418820c2),(858,p 0x54941c79e39482c418820c2)] ?_
  decide +kernel

theorem step84208 : Forces 13 101 10 [1,8,0,5,0,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145183⟩, True.intro⟩, step145184⟩, step145185⟩, True.intro⟩, step145186⟩, True.intro⟩, step145187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40584 : Forces 13 101 9 [1,8,0,5,0,0,7,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step84208
  decide +kernel

theorem step84209 : Forces 13 101 10 [1,0,8,5,0,0,7,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step223842 : Forces 13 101 12 [1,9,8,5,0,0,7,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step223843 : Forces 13 101 12 [1,9,8,5,11,0,7,0,3,0,4,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step223844 : Forces 13 101 12 [1,9,8,5,0,11,7,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step223845 : Forces 13 101 12 [1,9,8,5,0,0,7,11,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step223846 : Forces 13 101 12 [1,9,8,5,0,0,7,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145188 : Forces 13 101 11 [1,9,8,5,0,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223843⟩, step223844⟩, True.intro⟩, step223845⟩, True.intro⟩, step223846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84210 : Forces 13 101 10 [1,9,8,5,0,0,7,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145188
  decide +kernel

theorem step84211 : Forces 13 101 10 [1,0,8,5,9,0,7,0,3,0,4,2] [] Required := by
  refine priced 10005 [(313,p 0x19314932620e4c931439881cc3162882),(625,p 0xc98a495250726398a1cc4162882),(312,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step84212 : Forces 13 101 10 [1,0,8,5,0,9,7,0,3,0,4,2] [] Required := by
  refine priced 10002 [(294,p 0x1931492a4a0e25061e394818a3162882),(882,p 0x1931492a4a0e25061e314814a3122082),(295,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step84213 : Forces 13 101 10 [1,0,8,5,0,0,7,9,3,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c99e394818a3162882),(1,p 0x18c60a1082)] ?_
  decide +kernel

theorem step84214 : Forces 13 101 10 [1,0,8,5,0,0,7,0,3,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step40585 : Forces 13 101 9 [1,0,8,5,0,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84210⟩, True.intro⟩, True.intro⟩, step84211⟩, step84212⟩, True.intro⟩, step84213⟩, True.intro⟩, step84214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84215 : Forces 13 101 10 [1,0,0,5,8,0,7,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step223847 : Forces 13 101 12 [1,9,0,5,8,0,7,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223848 : Forces 13 101 12 [1,9,11,5,8,0,7,0,3,0,4,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step317247 : Forces 13 101 13 [1,9,0,5,8,11,7,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317248 : Forces 13 101 13 [1,9,12,5,8,11,7,0,3,0,4,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step317249 : Forces 13 101 13 [1,9,0,5,8,11,7,12,3,0,4,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step317250 : Forces 13 101 13 [1,9,0,5,8,11,7,0,3,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step223849 : Forces 13 101 12 [1,9,0,5,8,11,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317249⟩, True.intro⟩, step317250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223850 : Forces 13 101 12 [1,9,0,5,8,0,7,11,3,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c931439882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step223851 : Forces 13 101 12 [1,9,0,5,8,0,7,0,3,11,4,2] [] Required := by
  refine priced 9999 [(256,p 0x32620e4c831439882c518828c2),(1026,p 0x2a4a0e3c731439882c418820c2),(513,p 0x26420e3c631418c6)] ?_
  decide +kernel

theorem step145189 : Forces 13 101 11 [1,9,0,5,8,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223848⟩, True.intro⟩, True.intro⟩, step223849⟩, True.intro⟩, step223850⟩, True.intro⟩, step223851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84216 : Forces 13 101 10 [1,9,0,5,8,0,7,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145189
  decide +kernel

theorem step84217 : Forces 13 101 10 [1,0,9,5,8,0,7,0,3,0,4,2] [] Required := by
  refine priced 10005 [(313,p 0x19314932620e4c931439881cc3162882),(625,p 0xc98a495250726398a1cc4162882),(312,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step84218 : Forces 13 101 10 [1,0,0,5,8,9,7,0,3,0,4,2] [] Required := by
  refine priced 10001 [(345,p 0x19314932620e290612828941079a3082),(766,p 0x64c52499283884185922082),(153,p 0xc98a48942038a1082)] ?_
  decide +kernel

theorem step84219 : Forces 13 101 10 [1,0,0,5,8,0,7,9,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step84220 : Forces 13 101 10 [1,0,0,5,8,0,7,0,3,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step40586 : Forces 13 101 9 [1,0,0,5,8,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84216⟩, step84217⟩, True.intro⟩, True.intro⟩, step84218⟩, True.intro⟩, step84219⟩, True.intro⟩, step84220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40587 : Forces 13 101 9 [1,0,0,5,0,8,7,0,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step40588 : Forces 13 101 9 [1,0,0,5,0,0,7,8,3,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x326292314816a3934472906962882),(1,p 0x631838a1082)] ?_
  decide +kernel

theorem step40589 : Forces 13 101 9 [1,0,0,5,0,0,7,0,3,8,4,2] [] Required := by
  refine priced 16 [(1,p 0xc9483933c72906922082),(1,p 0x990838f34529048e1882),(1,p 0x990838f34529038e1882),(1,p 0xd2c529038a1082)] ?_
  decide +kernel

theorem step18335 : Forces 13 101 8 [1,0,0,5,0,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step40583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40584⟩, step40585⟩, True.intro⟩, step40586⟩, step40587⟩, True.intro⟩, step40588⟩, True.intro⟩, step40589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18336 : Forces 13 101 8 [1,0,0,5,0,0,0,7,3,0,4,2] [] Required := by
  refine priced 10000 [(690,p 0x64c52462905534472906962882),(344,p 0x64c52462904d33462905922082),(690,p 0xf34529438a1082),(345,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step18337 : Forces 13 101 8 [1,0,0,5,0,0,0,0,3,7,4,2] [] Required := by
  refine priced 10000 [(714,p 0x194d13c72906922082),(1429,p 0x1344f34529038e1882)] ?_
  decide +kernel

theorem step18338 : Forces 13 101 8 [1,0,0,0,5,0,0,0,3,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d320c51e5962882),(1,p 0xc98a4934d11cc51a4922082),(1,p 0x18a51344f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
