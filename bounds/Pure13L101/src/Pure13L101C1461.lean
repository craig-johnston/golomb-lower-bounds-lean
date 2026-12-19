import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step84221 : Forces 13 101 10 [1,7,0,0,5,0,0,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step145190 : Forces 13 101 11 [1,7,9,0,5,0,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step145191 : Forces 13 101 11 [1,7,9,10,5,0,0,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step223852 : Forces 13 101 12 [1,7,9,0,5,10,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step223853 : Forces 13 101 12 [1,7,9,11,5,10,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step317251 : Forces 13 101 13 [1,7,9,0,5,10,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317252 : Forces 13 101 13 [1,7,9,12,5,10,11,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step317253 : Forces 13 101 13 [1,7,9,0,5,10,11,12,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step317254 : Forces 13 101 13 [1,7,9,0,5,10,11,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step223854 : Forces 13 101 12 [1,7,9,0,5,10,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317253⟩, True.intro⟩, step317254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317255 : Forces 13 101 13 [1,7,9,0,5,10,0,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step317256 : Forces 13 101 13 [1,7,9,12,5,10,0,11,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step386540 : Forces 13 101 14 [1,7,9,0,5,10,12,11,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step386541 : Forces 13 101 14 [1,7,9,13,5,10,12,11,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step386542 : Forces 13 101 14 [1,7,9,0,5,10,12,11,3,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step317257 : Forces 13 101 13 [1,7,9,0,5,10,12,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step386540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317258 : Forces 13 101 13 [1,7,9,0,5,10,0,11,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step223855 : Forces 13 101 12 [1,7,9,0,5,10,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317256⟩, True.intro⟩, True.intro⟩, step317257⟩, True.intro⟩, True.intro⟩, step317258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223856 : Forces 13 101 12 [1,7,9,0,5,10,0,0,3,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step145192 : Forces 13 101 11 [1,7,9,0,5,10,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223853⟩, True.intro⟩, True.intro⟩, step223854⟩, step223855⟩, True.intro⟩, step223856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223857 : Forces 13 101 12 [1,7,9,0,5,0,10,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223858 : Forces 13 101 12 [1,7,9,11,5,0,10,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step223859 : Forces 13 101 12 [1,7,9,0,5,11,10,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step317259 : Forces 13 101 13 [1,7,9,0,5,0,10,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step317260 : Forces 13 101 13 [1,7,9,12,5,0,10,11,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step317261 : Forces 13 101 13 [1,7,9,0,5,12,10,11,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step317262 : Forces 13 101 13 [1,7,9,0,5,0,10,11,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step223860 : Forces 13 101 12 [1,7,9,0,5,0,10,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317260⟩, True.intro⟩, step317261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223861 : Forces 13 101 12 [1,7,9,0,5,0,10,0,3,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step145193 : Forces 13 101 11 [1,7,9,0,5,0,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223858⟩, True.intro⟩, step223859⟩, True.intro⟩, step223860⟩, True.intro⟩, step223861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223862 : Forces 13 101 12 [1,7,9,0,5,0,0,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step223863 : Forces 13 101 12 [1,7,9,11,5,0,0,10,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step223864 : Forces 13 101 12 [1,7,9,0,5,11,0,10,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step317263 : Forces 13 101 13 [1,7,9,0,5,0,11,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step317264 : Forces 13 101 13 [1,7,9,12,5,0,11,10,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step317265 : Forces 13 101 13 [1,7,9,0,5,12,11,10,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step317266 : Forces 13 101 13 [1,7,9,0,5,0,11,10,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step223865 : Forces 13 101 12 [1,7,9,0,5,0,11,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317264⟩, True.intro⟩, step317265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223866 : Forces 13 101 12 [1,7,9,0,5,0,0,10,3,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step145194 : Forces 13 101 11 [1,7,9,0,5,0,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step223862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223863⟩, True.intro⟩, step223864⟩, step223865⟩, True.intro⟩, True.intro⟩, step223866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145195 : Forces 13 101 11 [1,7,9,0,5,0,0,0,3,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step84222 : Forces 13 101 10 [1,7,9,0,5,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145191⟩, True.intro⟩, step145192⟩, step145193⟩, step145194⟩, True.intro⟩, step145195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145196 : Forces 13 101 11 [1,7,0,9,5,0,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step145197 : Forces 13 101 11 [1,7,10,9,5,0,0,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step223867 : Forces 13 101 12 [1,7,0,9,5,10,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223868 : Forces 13 101 12 [1,7,11,9,5,10,0,0,3,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x19314932992730939439c8),(417,p 0xc98a4933c739839ca)] ?_
  decide +kernel

theorem step317267 : Forces 13 101 13 [1,7,0,9,5,10,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317268 : Forces 13 101 13 [1,7,12,9,5,10,11,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step317269 : Forces 13 101 13 [1,7,0,9,5,10,11,12,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step317270 : Forces 13 101 13 [1,7,0,9,5,10,11,0,3,12,4,2] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step223869 : Forces 13 101 12 [1,7,0,9,5,10,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317269⟩, True.intro⟩, step317270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223870 : Forces 13 101 12 [1,7,0,9,5,10,0,11,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step223871 : Forces 13 101 12 [1,7,0,9,5,10,0,0,3,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step145198 : Forces 13 101 11 [1,7,0,9,5,10,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223869⟩, step223870⟩, True.intro⟩, step223871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223872 : Forces 13 101 12 [1,7,0,9,5,0,10,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step317271 : Forces 13 101 13 [1,7,11,9,5,0,10,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317272 : Forces 13 101 13 [1,7,11,9,5,12,10,0,3,0,4,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step317273 : Forces 13 101 13 [1,7,11,9,5,0,10,12,3,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step317274 : Forces 13 101 13 [1,7,11,9,5,0,10,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step223873 : Forces 13 101 12 [1,7,11,9,5,0,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317272⟩, True.intro⟩, step317273⟩, True.intro⟩, step317274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317275 : Forces 13 101 13 [1,7,0,9,5,11,10,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317276 : Forces 13 101 13 [1,7,12,9,5,11,10,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step317277 : Forces 13 101 13 [1,7,0,9,5,11,10,12,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step317278 : Forces 13 101 13 [1,7,0,9,5,11,10,0,3,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step223874 : Forces 13 101 12 [1,7,0,9,5,11,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317277⟩, True.intro⟩, step317278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223875 : Forces 13 101 12 [1,7,0,9,5,0,10,11,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step223876 : Forces 13 101 12 [1,7,0,9,5,0,10,0,3,11,4,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step145199 : Forces 13 101 11 [1,7,0,9,5,0,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223873⟩, True.intro⟩, True.intro⟩, step223874⟩, True.intro⟩, step223875⟩, True.intro⟩, step223876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223877 : Forces 13 101 12 [1,7,0,9,5,0,0,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step223878 : Forces 13 101 12 [1,7,11,9,5,0,0,10,3,0,4,2] [] Required := by
  refine priced 25 [(2,p 0x32629231482699062873103186),(1,p 0x19314914a4133c73143188)] ?_
  decide +kernel

theorem step317279 : Forces 13 101 13 [1,7,0,9,5,11,0,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step317280 : Forces 13 101 13 [1,7,12,9,5,11,0,10,3,0,4,2] [] Required := by
  refine priced 33 [(1,p 0xc98a48c520992730939439c8),(3,p 0x64c5245a904c939839ca)] ?_
  decide +kernel

theorem step317281 : Forces 13 101 13 [1,7,0,9,5,11,12,10,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step317282 : Forces 13 101 13 [1,7,0,9,5,11,0,10,3,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step223879 : Forces 13 101 12 [1,7,0,9,5,11,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317281⟩, True.intro⟩, True.intro⟩, step317282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317283 : Forces 13 101 13 [1,7,0,9,5,0,11,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step317284 : Forces 13 101 13 [1,7,12,9,5,0,11,10,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step317285 : Forces 13 101 13 [1,7,0,9,5,12,11,10,3,0,4,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step317286 : Forces 13 101 13 [1,7,0,9,5,0,11,10,3,12,4,2] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step223880 : Forces 13 101 12 [1,7,0,9,5,0,11,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317284⟩, True.intro⟩, True.intro⟩, step317285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223881 : Forces 13 101 12 [1,7,0,9,5,0,0,10,3,11,4,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step145200 : Forces 13 101 11 [1,7,0,9,5,0,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step223877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223878⟩, True.intro⟩, True.intro⟩, step223879⟩, step223880⟩, True.intro⟩, True.intro⟩, step223881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145201 : Forces 13 101 11 [1,7,0,9,5,0,0,0,3,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step84223 : Forces 13 101 10 [1,7,0,9,5,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145197⟩, True.intro⟩, True.intro⟩, step145198⟩, step145199⟩, step145200⟩, True.intro⟩, step145201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145202 : Forces 13 101 11 [1,7,0,0,5,9,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step223882 : Forces 13 101 12 [1,7,10,0,5,9,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step223883 : Forces 13 101 12 [1,7,10,11,5,9,0,0,3,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x19314932992730939439c8),(417,p 0xc98a4933c739839ca)] ?_
  decide +kernel

theorem step317287 : Forces 13 101 13 [1,7,10,0,5,9,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317288 : Forces 13 101 13 [1,7,10,12,5,9,11,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step386543 : Forces 13 101 14 [1,7,10,0,5,9,11,12,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step386544 : Forces 13 101 14 [1,7,10,13,5,9,11,12,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step386545 : Forces 13 101 14 [1,7,10,0,5,9,11,12,3,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step317289 : Forces 13 101 13 [1,7,10,0,5,9,11,12,3,0,4,2] [] Required := by
  refine splitGap ?_ step386543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317290 : Forces 13 101 13 [1,7,10,0,5,9,11,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step223884 : Forces 13 101 12 [1,7,10,0,5,9,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317289⟩, True.intro⟩, step317290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223885 : Forces 13 101 12 [1,7,10,0,5,9,0,11,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step223886 : Forces 13 101 12 [1,7,10,0,5,9,0,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145203 : Forces 13 101 11 [1,7,10,0,5,9,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223883⟩, True.intro⟩, True.intro⟩, step223884⟩, step223885⟩, True.intro⟩, step223886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223887 : Forces 13 101 12 [1,7,0,10,5,9,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223888 : Forces 13 101 12 [1,7,11,10,5,9,0,0,3,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x19314932992730939439c8),(417,p 0xc98a4933c739839ca)] ?_
  decide +kernel

theorem step317291 : Forces 13 101 13 [1,7,0,10,5,9,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317292 : Forces 13 101 13 [1,7,12,10,5,9,11,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step317293 : Forces 13 101 13 [1,7,0,10,5,9,11,12,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step317294 : Forces 13 101 13 [1,7,0,10,5,9,11,0,3,12,4,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step223889 : Forces 13 101 12 [1,7,0,10,5,9,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317293⟩, True.intro⟩, step317294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223890 : Forces 13 101 12 [1,7,0,10,5,9,0,11,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step223891 : Forces 13 101 12 [1,7,0,10,5,9,0,0,3,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step145204 : Forces 13 101 11 [1,7,0,10,5,9,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223889⟩, step223890⟩, True.intro⟩, step223891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223892 : Forces 13 101 12 [1,7,0,0,5,9,10,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step223893 : Forces 13 101 12 [1,7,11,0,5,9,10,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step317295 : Forces 13 101 13 [1,7,0,11,5,9,10,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317296 : Forces 13 101 13 [1,7,12,11,5,9,10,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step317297 : Forces 13 101 13 [1,7,0,11,5,9,10,12,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step317298 : Forces 13 101 13 [1,7,0,11,5,9,10,0,3,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step223894 : Forces 13 101 12 [1,7,0,11,5,9,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317297⟩, True.intro⟩, step317298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223895 : Forces 13 101 12 [1,7,0,0,5,9,10,11,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step223896 : Forces 13 101 12 [1,7,0,0,5,9,10,0,3,11,4,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step145205 : Forces 13 101 11 [1,7,0,0,5,9,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223893⟩, step223894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223895⟩, True.intro⟩, step223896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223897 : Forces 13 101 12 [1,7,0,0,5,9,0,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step317299 : Forces 13 101 13 [1,7,11,0,5,9,0,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step317300 : Forces 13 101 13 [1,7,11,12,5,9,0,10,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step440806 : Forces 13 101 16 [1,7,11,0,5,9,12,10,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440807 : Forces 13 101 16 [1,7,11,15,5,9,12,10,3,0,4,2] [] Required := by
  refine collision 0 4 5 9 34 ?_
  decide +kernel

theorem step440808 : Forces 13 101 16 [1,7,11,0,5,9,12,10,3,15,4,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step423521 : Forces 13 101 15 [1,7,11,0,5,9,12,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step440806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386546 : Forces 13 101 14 [1,7,11,0,5,9,12,10,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step423521
  decide +kernel

theorem step317301 : Forces 13 101 13 [1,7,11,0,5,9,12,10,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step386546
  decide +kernel

theorem step317302 : Forces 13 101 13 [1,7,11,0,5,9,0,10,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step223898 : Forces 13 101 12 [1,7,11,0,5,9,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317300⟩, True.intro⟩, True.intro⟩, step317301⟩, True.intro⟩, True.intro⟩, step317302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317303 : Forces 13 101 13 [1,7,0,11,5,9,0,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step317304 : Forces 13 101 13 [1,7,12,11,5,9,0,10,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step317305 : Forces 13 101 13 [1,7,0,11,5,9,12,10,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step317306 : Forces 13 101 13 [1,7,0,11,5,9,0,10,3,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step223899 : Forces 13 101 12 [1,7,0,11,5,9,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317305⟩, True.intro⟩, True.intro⟩, step317306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317307 : Forces 13 101 13 [1,7,0,0,5,9,11,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step317308 : Forces 13 101 13 [1,7,12,0,5,9,11,10,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step317309 : Forces 13 101 13 [1,7,0,12,5,9,11,10,3,0,4,2] [] Required := by
  refine priced 10000 [(179,p 0xc98a48c520528e34618830c2),(535,p 0xc98a48c520528e34518828c2),(179,p 0x64c524629034518828c2),(178,p 0x64c524529024318818c2)] ?_
  decide +kernel

theorem step317310 : Forces 13 101 13 [1,7,0,0,5,9,11,10,3,12,4,2] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step223900 : Forces 13 101 12 [1,7,0,0,5,9,11,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317308⟩, step317309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223901 : Forces 13 101 12 [1,7,0,0,5,9,0,10,3,11,4,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step145206 : Forces 13 101 11 [1,7,0,0,5,9,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step223897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223898⟩, step223899⟩, True.intro⟩, True.intro⟩, step223900⟩, True.intro⟩, True.intro⟩, step223901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145207 : Forces 13 101 11 [1,7,0,0,5,9,0,0,3,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step84224 : Forces 13 101 10 [1,7,0,0,5,9,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145203⟩, step145204⟩, True.intro⟩, True.intro⟩, step145205⟩, step145206⟩, True.intro⟩, step145207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145208 : Forces 13 101 11 [1,7,0,0,5,0,9,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step223902 : Forces 13 101 12 [1,7,10,0,5,0,9,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step317311 : Forces 13 101 13 [1,7,10,11,5,0,9,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317312 : Forces 13 101 13 [1,7,10,11,5,12,9,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step317313 : Forces 13 101 13 [1,7,10,11,5,0,9,12,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step317314 : Forces 13 101 13 [1,7,10,11,5,0,9,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step223903 : Forces 13 101 12 [1,7,10,11,5,0,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317312⟩, True.intro⟩, step317313⟩, True.intro⟩, step317314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317315 : Forces 13 101 13 [1,7,10,0,5,11,9,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317316 : Forces 13 101 13 [1,7,10,12,5,11,9,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step386547 : Forces 13 101 14 [1,7,10,0,5,11,9,12,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step386548 : Forces 13 101 14 [1,7,10,13,5,11,9,12,3,0,4,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step386549 : Forces 13 101 14 [1,7,10,0,5,11,9,12,3,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step317317 : Forces 13 101 13 [1,7,10,0,5,11,9,12,3,0,4,2] [] Required := by
  refine splitGap ?_ step386547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317318 : Forces 13 101 13 [1,7,10,0,5,11,9,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step223904 : Forces 13 101 12 [1,7,10,0,5,11,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317317⟩, True.intro⟩, step317318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317319 : Forces 13 101 13 [1,7,10,0,5,0,9,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step317320 : Forces 13 101 13 [1,7,10,12,5,0,9,11,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step317321 : Forces 13 101 13 [1,7,10,0,5,12,9,11,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step317322 : Forces 13 101 13 [1,7,10,0,5,0,9,11,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step223905 : Forces 13 101 12 [1,7,10,0,5,0,9,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317320⟩, True.intro⟩, step317321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223906 : Forces 13 101 12 [1,7,10,0,5,0,9,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145209 : Forces 13 101 11 [1,7,10,0,5,0,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223903⟩, True.intro⟩, step223904⟩, True.intro⟩, step223905⟩, True.intro⟩, step223906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223907 : Forces 13 101 12 [1,7,0,10,5,0,9,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step317323 : Forces 13 101 13 [1,7,11,10,5,0,9,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317324 : Forces 13 101 13 [1,7,11,10,5,12,9,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step317325 : Forces 13 101 13 [1,7,11,10,5,0,9,12,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step317326 : Forces 13 101 13 [1,7,11,10,5,0,9,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step223908 : Forces 13 101 12 [1,7,11,10,5,0,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317324⟩, True.intro⟩, step317325⟩, True.intro⟩, step317326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317327 : Forces 13 101 13 [1,7,0,10,5,11,9,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317328 : Forces 13 101 13 [1,7,12,10,5,11,9,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step317329 : Forces 13 101 13 [1,7,0,10,5,11,9,12,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step317330 : Forces 13 101 13 [1,7,0,10,5,11,9,0,3,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step223909 : Forces 13 101 12 [1,7,0,10,5,11,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317329⟩, True.intro⟩, step317330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317331 : Forces 13 101 13 [1,7,0,10,5,0,9,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step317332 : Forces 13 101 13 [1,7,12,10,5,0,9,11,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step317333 : Forces 13 101 13 [1,7,0,10,5,12,9,11,3,0,4,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step317334 : Forces 13 101 13 [1,7,0,10,5,0,9,11,3,12,4,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step223910 : Forces 13 101 12 [1,7,0,10,5,0,9,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317332⟩, True.intro⟩, True.intro⟩, step317333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223911 : Forces 13 101 12 [1,7,0,10,5,0,9,0,3,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step145210 : Forces 13 101 11 [1,7,0,10,5,0,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223908⟩, True.intro⟩, True.intro⟩, step223909⟩, True.intro⟩, step223910⟩, True.intro⟩, step223911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223912 : Forces 13 101 12 [1,7,0,0,5,10,9,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step223913 : Forces 13 101 12 [1,7,11,0,5,10,9,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step317335 : Forces 13 101 13 [1,7,0,11,5,10,9,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317336 : Forces 13 101 13 [1,7,12,11,5,10,9,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step317337 : Forces 13 101 13 [1,7,0,11,5,10,9,12,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step317338 : Forces 13 101 13 [1,7,0,11,5,10,9,0,3,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step223914 : Forces 13 101 12 [1,7,0,11,5,10,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317337⟩, True.intro⟩, step317338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317339 : Forces 13 101 13 [1,7,0,0,5,10,9,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step317340 : Forces 13 101 13 [1,7,12,0,5,10,9,11,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step317341 : Forces 13 101 13 [1,7,0,12,5,10,9,11,3,0,4,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step317342 : Forces 13 101 13 [1,7,0,0,5,10,9,11,3,12,4,2] [] Required := by
  refine collision 5 7 8 11 19 ?_
  decide +kernel

theorem step223915 : Forces 13 101 12 [1,7,0,0,5,10,9,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317340⟩, step317341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223916 : Forces 13 101 12 [1,7,0,0,5,10,9,0,3,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step145211 : Forces 13 101 11 [1,7,0,0,5,10,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223913⟩, step223914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223915⟩, True.intro⟩, step223916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223917 : Forces 13 101 12 [1,7,0,0,5,0,9,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step223918 : Forces 13 101 12 [1,7,11,0,5,0,9,10,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step317343 : Forces 13 101 13 [1,7,0,11,5,0,9,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step317344 : Forces 13 101 13 [1,7,12,11,5,0,9,10,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step317345 : Forces 13 101 13 [1,7,0,11,5,12,9,10,3,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step317346 : Forces 13 101 13 [1,7,0,11,5,0,9,10,3,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step223919 : Forces 13 101 12 [1,7,0,11,5,0,9,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317344⟩, True.intro⟩, True.intro⟩, step317345⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317347 : Forces 13 101 13 [1,7,0,0,5,11,9,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step317348 : Forces 13 101 13 [1,7,12,0,5,11,9,10,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step317349 : Forces 13 101 13 [1,7,0,12,5,11,9,10,3,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step317350 : Forces 13 101 13 [1,7,0,0,5,11,9,10,3,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step223920 : Forces 13 101 12 [1,7,0,0,5,11,9,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317348⟩, step317349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223921 : Forces 13 101 12 [1,7,0,0,5,0,9,10,3,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step145212 : Forces 13 101 11 [1,7,0,0,5,0,9,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step223917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223918⟩, step223919⟩, True.intro⟩, step223920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145213 : Forces 13 101 11 [1,7,0,0,5,0,9,0,3,10,4,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step84225 : Forces 13 101 10 [1,7,0,0,5,0,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145209⟩, step145210⟩, True.intro⟩, step145211⟩, True.intro⟩, step145212⟩, True.intro⟩, step145213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145214 : Forces 13 101 11 [1,7,0,0,5,0,0,9,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step223922 : Forces 13 101 12 [1,7,10,0,5,0,0,9,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step223923 : Forces 13 101 12 [1,7,10,11,5,0,0,9,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062863103186),(1,p 0x39ce)] ?_
  decide +kernel

theorem step386550 : Forces 13 101 14 [1,7,10,0,5,11,0,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step386551 : Forces 13 101 14 [1,7,10,13,5,11,0,9,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step423522 : Forces 13 101 15 [1,7,10,0,5,11,13,9,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423523 : Forces 13 101 15 [1,7,10,14,5,11,13,9,3,0,4,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step423524 : Forces 13 101 15 [1,7,10,0,5,11,13,9,3,14,4,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step386552 : Forces 13 101 14 [1,7,10,0,5,11,13,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step423522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386553 : Forces 13 101 14 [1,7,10,0,5,11,0,9,3,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step317351 : Forces 13 101 13 [1,7,10,0,5,11,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386551⟩, True.intro⟩, True.intro⟩, step386552⟩, True.intro⟩, True.intro⟩, step386553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223924 : Forces 13 101 12 [1,7,10,0,5,11,0,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317351
  decide +kernel

theorem step386554 : Forces 13 101 14 [1,7,10,0,5,0,11,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step386555 : Forces 13 101 14 [1,7,10,13,5,0,11,9,3,0,4,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step386556 : Forces 13 101 14 [1,7,10,0,5,13,11,9,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step386557 : Forces 13 101 14 [1,7,10,0,5,0,11,9,3,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step317352 : Forces 13 101 13 [1,7,10,0,5,0,11,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386555⟩, True.intro⟩, step386556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223925 : Forces 13 101 12 [1,7,10,0,5,0,11,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317352
  decide +kernel

theorem step223926 : Forces 13 101 12 [1,7,10,0,5,0,0,9,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145215 : Forces 13 101 11 [1,7,10,0,5,0,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step223922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223923⟩, True.intro⟩, step223924⟩, step223925⟩, True.intro⟩, True.intro⟩, step223926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145216 : Forces 13 101 11 [1,7,0,10,5,0,0,9,3,0,4,2] [] Required := by
  refine priced 4999 [(345,p 0x19314918a4154c9314398834518828c2),(172,p 0x19314918a4134c731431882c518828c2)] ?_
  decide +kernel

theorem step223927 : Forces 13 101 12 [1,7,0,0,5,10,0,9,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step386558 : Forces 13 101 14 [1,7,11,0,5,10,0,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step386559 : Forces 13 101 14 [1,7,11,13,5,10,0,9,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step423525 : Forces 13 101 15 [1,7,11,0,5,10,13,9,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423526 : Forces 13 101 15 [1,7,11,14,5,10,13,9,3,0,4,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step423527 : Forces 13 101 15 [1,7,11,0,5,10,13,9,3,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step386560 : Forces 13 101 14 [1,7,11,0,5,10,13,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step423525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386561 : Forces 13 101 14 [1,7,11,0,5,10,0,9,3,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step317353 : Forces 13 101 13 [1,7,11,0,5,10,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386559⟩, True.intro⟩, True.intro⟩, step386560⟩, True.intro⟩, True.intro⟩, step386561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223928 : Forces 13 101 12 [1,7,11,0,5,10,0,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317353
  decide +kernel

theorem step386562 : Forces 13 101 14 [1,7,0,11,5,10,0,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step386563 : Forces 13 101 14 [1,7,13,11,5,10,0,9,3,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step386564 : Forces 13 101 14 [1,7,0,11,5,10,13,9,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step386565 : Forces 13 101 14 [1,7,0,11,5,10,0,9,3,13,4,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step317354 : Forces 13 101 13 [1,7,0,11,5,10,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386564⟩, True.intro⟩, True.intro⟩, step386565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223929 : Forces 13 101 12 [1,7,0,11,5,10,0,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317354
  decide +kernel

theorem step223930 : Forces 13 101 12 [1,7,0,0,5,10,11,9,3,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f34518828c2),(454,p 0x326292314814a38f34518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step223931 : Forces 13 101 12 [1,7,0,0,5,10,0,9,3,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step145217 : Forces 13 101 11 [1,7,0,0,5,10,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step223927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223928⟩, step223929⟩, True.intro⟩, True.intro⟩, step223930⟩, True.intro⟩, True.intro⟩, step223931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223932 : Forces 13 101 12 [1,7,0,0,5,0,10,9,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step223933 : Forces 13 101 12 [1,7,11,0,5,0,10,9,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step223934 : Forces 13 101 12 [1,7,0,11,5,0,10,9,3,0,4,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c9314398834518828c2)] ?_
  decide +kernel

theorem step223935 : Forces 13 101 12 [1,7,0,0,5,11,10,9,3,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f34518828c2),(454,p 0x326292314814a38f34518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step223936 : Forces 13 101 12 [1,7,0,0,5,0,10,9,3,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step145218 : Forces 13 101 11 [1,7,0,0,5,0,10,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step223932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223933⟩, step223934⟩, True.intro⟩, step223935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145219 : Forces 13 101 11 [1,7,0,0,5,0,0,9,3,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step84226 : Forces 13 101 10 [1,7,0,0,5,0,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step145214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145215⟩, step145216⟩, True.intro⟩, step145217⟩, step145218⟩, True.intro⟩, True.intro⟩, step145219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84227 : Forces 13 101 10 [1,7,0,0,5,0,0,0,3,9,4,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step40590 : Forces 13 101 9 [1,7,0,0,5,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84222⟩, step84223⟩, True.intro⟩, step84224⟩, step84225⟩, step84226⟩, True.intro⟩, step84227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18339 : Forces 13 101 8 [1,7,0,0,5,0,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step40590
  decide +kernel

end Pure13L101
