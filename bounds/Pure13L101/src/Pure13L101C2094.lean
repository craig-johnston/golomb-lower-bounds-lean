import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step98387 : Forces 13 101 10 [2,4,0,1,0,7,0,0,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step98388 : Forces 13 101 10 [2,4,9,1,0,7,0,0,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step98389 : Forces 13 101 10 [2,4,0,1,9,7,0,0,0,0,5,3] [] Required := by
  refine priced 10000 [(789,p 0x32cb2992730839441c834618828c2),(264,p 0x32ca6890730739439c824418818c2),(263,p 0xca689e39cc)] ?_
  decide +kernel

theorem step164271 : Forces 13 101 11 [2,4,0,1,0,7,9,0,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step164272 : Forces 13 101 11 [2,4,10,1,0,7,9,0,0,0,5,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step164273 : Forces 13 101 11 [2,4,0,1,10,7,9,0,0,0,5,3] [] Required := by
  refine priced 10002 [(385,p 0x196572507128308414420834618830c2),(384,p 0x6594c941c420c2c518820c2),(385,p 0x6574c841c420c24418820c2),(2692,p 0xaa64210)] ?_
  decide +kernel

theorem step251254 : Forces 13 101 12 [2,4,0,1,0,7,9,10,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251255 : Forces 13 101 12 [2,4,11,1,0,7,9,10,0,0,5,3] [] Required := by
  refine collision 1 4 5 7 16 ?_
  decide +kernel

theorem step251256 : Forces 13 101 12 [2,4,0,1,11,7,9,10,0,0,5,3] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step347865 : Forces 13 101 13 [2,4,0,1,0,7,9,10,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347866 : Forces 13 101 13 [2,4,12,1,0,7,9,10,11,0,5,3] [] Required := by
  refine collision 0 4 6 8 19 ?_
  decide +kernel

theorem step347867 : Forces 13 101 13 [2,4,0,1,12,7,9,10,11,0,5,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step403240 : Forces 13 101 14 [2,4,0,1,0,7,9,10,11,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step403241 : Forces 13 101 14 [2,4,13,1,0,7,9,10,11,12,5,3] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step403242 : Forces 13 101 14 [2,4,0,1,13,7,9,10,11,12,5,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step347868 : Forces 13 101 13 [2,4,0,1,0,7,9,10,11,12,5,3] [] Required := by
  refine splitGap ?_ step403240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403241⟩, True.intro⟩, step403242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251257 : Forces 13 101 12 [2,4,0,1,0,7,9,10,11,0,5,3] [] Required := by
  refine splitGap ?_ step347865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347866⟩, True.intro⟩, step347867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251258 : Forces 13 101 12 [2,4,0,1,0,7,9,10,0,11,5,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step164274 : Forces 13 101 11 [2,4,0,1,0,7,9,10,0,0,5,3] [] Required := by
  refine splitGap ?_ step251254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251255⟩, True.intro⟩, step251256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251257⟩, step251258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251259 : Forces 13 101 12 [2,4,0,1,0,7,9,0,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step251260 : Forces 13 101 12 [2,4,11,1,0,7,9,0,10,0,5,3] [] Required := by
  refine collision 1 4 5 7 16 ?_
  decide +kernel

theorem step251261 : Forces 13 101 12 [2,4,0,1,11,7,9,0,10,0,5,3] [] Required := by
  refine priced 9997 [(333,p 0xc98a4992907148309414420834618830c2),(1000,p 0x3262924c941c420c24418820c2),(334,p 0xa5284210)] ?_
  decide +kernel

theorem step347869 : Forces 13 101 13 [2,4,0,1,0,7,9,11,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347870 : Forces 13 101 13 [2,4,12,1,0,7,9,11,10,0,5,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step347871 : Forces 13 101 13 [2,4,0,1,12,7,9,11,10,0,5,3] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step347872 : Forces 13 101 13 [2,4,0,1,0,7,9,11,10,12,5,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step251262 : Forces 13 101 12 [2,4,0,1,0,7,9,11,10,0,5,3] [] Required := by
  refine splitGap ?_ step347869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347870⟩, True.intro⟩, step347871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251263 : Forces 13 101 12 [2,4,0,1,0,7,9,0,10,11,5,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step164275 : Forces 13 101 11 [2,4,0,1,0,7,9,0,10,0,5,3] [] Required := by
  refine splitGap ?_ step251259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251260⟩, True.intro⟩, step251261⟩, True.intro⟩, True.intro⟩, step251262⟩, True.intro⟩, step251263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251264 : Forces 13 101 12 [2,4,0,1,0,7,9,0,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step251265 : Forces 13 101 12 [2,4,11,1,0,7,9,0,0,10,5,3] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step251266 : Forces 13 101 12 [2,4,0,1,11,7,9,0,0,10,5,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step347873 : Forces 13 101 13 [2,4,0,1,0,7,9,11,0,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347874 : Forces 13 101 13 [2,4,12,1,0,7,9,11,0,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step347875 : Forces 13 101 13 [2,4,0,1,12,7,9,11,0,10,5,3] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step347876 : Forces 13 101 13 [2,4,0,1,0,7,9,11,12,10,5,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step251267 : Forces 13 101 12 [2,4,0,1,0,7,9,11,0,10,5,3] [] Required := by
  refine splitGap ?_ step347873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347874⟩, True.intro⟩, step347875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251268 : Forces 13 101 12 [2,4,0,1,0,7,9,0,11,10,5,3] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step164276 : Forces 13 101 11 [2,4,0,1,0,7,9,0,0,10,5,3] [] Required := by
  refine splitGap ?_ step251264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251265⟩, True.intro⟩, step251266⟩, True.intro⟩, True.intro⟩, step251267⟩, step251268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98390 : Forces 13 101 10 [2,4,0,1,0,7,9,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step164271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164272⟩, True.intro⟩, step164273⟩, True.intro⟩, True.intro⟩, step164274⟩, step164275⟩, step164276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164277 : Forces 13 101 11 [2,4,0,1,0,7,0,9,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164278 : Forces 13 101 11 [2,4,10,1,0,7,0,9,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step164279 : Forces 13 101 11 [2,4,0,1,10,7,0,9,0,0,5,3] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0b92730839441c834618828c2),(454,p 0x1964c4a0992730839441c834618828c2)] ?_
  decide +kernel

theorem step251269 : Forces 13 101 12 [2,4,0,1,0,7,10,9,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251270 : Forces 13 101 12 [2,4,11,1,0,7,10,9,0,0,5,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step251271 : Forces 13 101 12 [2,4,0,1,11,7,10,9,0,0,5,3] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step347877 : Forces 13 101 13 [2,4,0,1,0,7,10,9,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347878 : Forces 13 101 13 [2,4,12,1,0,7,10,9,11,0,5,3] [] Required := by
  refine collision 0 4 6 8 19 ?_
  decide +kernel

theorem step347879 : Forces 13 101 13 [2,4,0,1,12,7,10,9,11,0,5,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step347880 : Forces 13 101 13 [2,4,0,1,0,7,10,9,11,12,5,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step251272 : Forces 13 101 12 [2,4,0,1,0,7,10,9,11,0,5,3] [] Required := by
  refine splitGap ?_ step347877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347878⟩, True.intro⟩, step347879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251273 : Forces 13 101 12 [2,4,0,1,0,7,10,9,0,11,5,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step164280 : Forces 13 101 11 [2,4,0,1,0,7,10,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step251269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251270⟩, True.intro⟩, step251271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251272⟩, step251273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251274 : Forces 13 101 12 [2,4,0,1,0,7,0,9,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251275 : Forces 13 101 12 [2,4,11,1,0,7,0,9,10,0,5,3] [] Required := by
  refine priced 13 [(1,p 0xc98a48a520992730f18a40a51852882942),(1,p 0xc98a49320e61e3148)] ?_
  decide +kernel

theorem step251276 : Forces 13 101 12 [2,4,0,1,11,7,0,9,10,0,5,3] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step347881 : Forces 13 101 13 [2,4,0,1,0,7,11,9,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347882 : Forces 13 101 13 [2,4,12,1,0,7,11,9,10,0,5,3] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step347883 : Forces 13 101 13 [2,4,0,1,12,7,11,9,10,0,5,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step347884 : Forces 13 101 13 [2,4,0,1,0,7,11,9,10,12,5,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step251277 : Forces 13 101 12 [2,4,0,1,0,7,11,9,10,0,5,3] [] Required := by
  refine splitGap ?_ step347881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347882⟩, True.intro⟩, step347883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251278 : Forces 13 101 12 [2,4,0,1,0,7,0,9,10,11,5,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step164281 : Forces 13 101 11 [2,4,0,1,0,7,0,9,10,0,5,3] [] Required := by
  refine splitGap ?_ step251274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251275⟩, True.intro⟩, step251276⟩, True.intro⟩, step251277⟩, True.intro⟩, True.intro⟩, step251278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251279 : Forces 13 101 12 [2,4,0,1,0,7,0,9,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251280 : Forces 13 101 12 [2,4,11,1,0,7,0,9,0,10,5,3] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step251281 : Forces 13 101 12 [2,4,0,1,11,7,0,9,0,10,5,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step251282 : Forces 13 101 12 [2,4,0,1,0,7,11,9,0,10,5,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step347885 : Forces 13 101 13 [2,4,0,1,0,7,0,9,11,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step347886 : Forces 13 101 13 [2,4,12,1,0,7,0,9,11,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step347887 : Forces 13 101 13 [2,4,0,1,12,7,0,9,11,10,5,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step347888 : Forces 13 101 13 [2,4,0,1,0,7,12,9,11,10,5,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step251283 : Forces 13 101 12 [2,4,0,1,0,7,0,9,11,10,5,3] [] Required := by
  refine splitGap ?_ step347885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347886⟩, True.intro⟩, step347887⟩, True.intro⟩, step347888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164282 : Forces 13 101 11 [2,4,0,1,0,7,0,9,0,10,5,3] [] Required := by
  refine splitGap ?_ step251279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251280⟩, True.intro⟩, step251281⟩, True.intro⟩, step251282⟩, True.intro⟩, step251283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98391 : Forces 13 101 10 [2,4,0,1,0,7,0,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step164277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164278⟩, True.intro⟩, step164279⟩, True.intro⟩, step164280⟩, True.intro⟩, step164281⟩, step164282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164283 : Forces 13 101 11 [2,4,0,1,0,7,0,0,9,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164284 : Forces 13 101 11 [2,4,10,1,0,7,0,0,9,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step164285 : Forces 13 101 11 [2,4,0,1,10,7,0,0,9,0,5,3] [] Required := by
  refine priced 9997 [(833,p 0x19314932992730839441c834618830c2),(1667,p 0xa52839ce)] ?_
  decide +kernel

theorem step251284 : Forces 13 101 12 [2,4,0,1,0,7,10,0,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step251285 : Forces 13 101 12 [2,4,11,1,0,7,10,0,9,0,5,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step251286 : Forces 13 101 12 [2,4,0,1,11,7,10,0,9,0,5,3] [] Required := by
  refine priced 10000 [(435,p 0xc98a4992907128308414420834618828c2),(869,p 0x3262924c941c420c24418820c2),(435,p 0xa5284210)] ?_
  decide +kernel

theorem step347889 : Forces 13 101 13 [2,4,0,1,0,7,10,11,9,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347890 : Forces 13 101 13 [2,4,12,1,0,7,10,11,9,0,5,3] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step347891 : Forces 13 101 13 [2,4,0,1,12,7,10,11,9,0,5,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step347892 : Forces 13 101 13 [2,4,0,1,0,7,10,11,9,12,5,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step251287 : Forces 13 101 12 [2,4,0,1,0,7,10,11,9,0,5,3] [] Required := by
  refine splitGap ?_ step347889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347890⟩, True.intro⟩, step347891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251288 : Forces 13 101 12 [2,4,0,1,0,7,10,0,9,11,5,3] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step164286 : Forces 13 101 11 [2,4,0,1,0,7,10,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step251284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251285⟩, True.intro⟩, step251286⟩, True.intro⟩, True.intro⟩, step251287⟩, True.intro⟩, step251288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251289 : Forces 13 101 12 [2,4,0,1,0,7,0,10,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251290 : Forces 13 101 12 [2,4,11,1,0,7,0,10,9,0,5,3] [] Required := by
  refine priced 13 [(1,p 0xc98a48a520992730f18a40a51852882942),(1,p 0xc98a49320e61e3148)] ?_
  decide +kernel

theorem step251291 : Forces 13 101 12 [2,4,0,1,11,7,0,10,9,0,5,3] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step347893 : Forces 13 101 13 [2,4,0,1,0,7,11,10,9,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347894 : Forces 13 101 13 [2,4,12,1,0,7,11,10,9,0,5,3] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step347895 : Forces 13 101 13 [2,4,0,1,12,7,11,10,9,0,5,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step347896 : Forces 13 101 13 [2,4,0,1,0,7,11,10,9,12,5,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step251292 : Forces 13 101 12 [2,4,0,1,0,7,11,10,9,0,5,3] [] Required := by
  refine splitGap ?_ step347893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347894⟩, True.intro⟩, step347895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251293 : Forces 13 101 12 [2,4,0,1,0,7,0,10,9,11,5,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step164287 : Forces 13 101 11 [2,4,0,1,0,7,0,10,9,0,5,3] [] Required := by
  refine splitGap ?_ step251289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251290⟩, True.intro⟩, step251291⟩, True.intro⟩, step251292⟩, True.intro⟩, True.intro⟩, step251293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164288 : Forces 13 101 11 [2,4,0,1,0,7,0,0,9,10,5,3] [] Required := by
  refine priced 10003 [(714,p 0x65320e61e39482c518820c2),(715,p 0x55320e61e394824418820c2)] ?_
  decide +kernel

theorem step98392 : Forces 13 101 10 [2,4,0,1,0,7,0,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step164283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164284⟩, True.intro⟩, step164285⟩, True.intro⟩, step164286⟩, step164287⟩, True.intro⟩, step164288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164289 : Forces 13 101 11 [2,4,0,1,0,7,0,0,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164290 : Forces 13 101 11 [2,4,10,1,0,7,0,0,0,9,5,3] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step164291 : Forces 13 101 11 [2,4,0,1,10,7,0,0,0,9,5,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step164292 : Forces 13 101 11 [2,4,0,1,0,7,10,0,0,9,5,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step251294 : Forces 13 101 12 [2,4,0,1,0,7,0,10,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251295 : Forces 13 101 12 [2,4,11,1,0,7,0,10,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step251296 : Forces 13 101 12 [2,4,0,1,11,7,0,10,0,9,5,3] [] Required := by
  refine priced 8 [(1,p 0x64a4a0890730739439c82c518820c2),(2,p 0x94a439ce)] ?_
  decide +kernel

theorem step347897 : Forces 13 101 13 [2,4,0,1,0,7,11,10,0,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347898 : Forces 13 101 13 [2,4,12,1,0,7,11,10,0,9,5,3] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step444380 : Forces 13 101 16 [2,4,0,1,12,7,11,10,0,9,5,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444381 : Forces 13 101 16 [2,4,15,1,12,7,11,10,0,9,5,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step449186 : Forces 13 101 17 [2,4,0,1,12,7,11,10,15,9,5,3] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449187 : Forces 13 101 17 [2,4,16,1,12,7,11,10,15,9,5,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step444382 : Forces 13 101 16 [2,4,0,1,12,7,11,10,15,9,5,3] [] Required := by
  refine splitGap ?_ step449186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431777 : Forces 13 101 15 [2,4,0,1,12,7,11,10,0,9,5,3] [] Required := by
  refine splitGap ?_ step444380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403243 : Forces 13 101 14 [2,4,0,1,12,7,11,10,0,9,5,3] [] Required := by
  refine advance 9 11 ?_ step431777
  decide +kernel

theorem step347899 : Forces 13 101 13 [2,4,0,1,12,7,11,10,0,9,5,3] [] Required := by
  refine advance 3 5 ?_ step403243
  decide +kernel

theorem step347900 : Forces 13 101 13 [2,4,0,1,0,7,11,10,12,9,5,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step251297 : Forces 13 101 12 [2,4,0,1,0,7,11,10,0,9,5,3] [] Required := by
  refine splitGap ?_ step347897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347898⟩, True.intro⟩, step347899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251298 : Forces 13 101 12 [2,4,0,1,0,7,0,10,11,9,5,3] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step164293 : Forces 13 101 11 [2,4,0,1,0,7,0,10,0,9,5,3] [] Required := by
  refine splitGap ?_ step251294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251295⟩, True.intro⟩, step251296⟩, True.intro⟩, step251297⟩, True.intro⟩, step251298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164294 : Forces 13 101 11 [2,4,0,1,0,7,0,0,10,9,5,3] [] Required := by
  refine priced 10003 [(714,p 0x65320e61e39482c518820c2),(715,p 0x55320e61e394824418820c2)] ?_
  decide +kernel

theorem step98393 : Forces 13 101 10 [2,4,0,1,0,7,0,0,0,9,5,3] [] Required := by
  refine splitGap ?_ step164289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164290⟩, True.intro⟩, step164291⟩, True.intro⟩, step164292⟩, step164293⟩, step164294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48114 : Forces 13 101 9 [2,4,0,1,0,7,0,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step98387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98388⟩, True.intro⟩, step98389⟩, True.intro⟩, step98390⟩, step98391⟩, step98392⟩, step98393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21026 : Forces 13 101 8 [2,4,0,1,0,7,0,0,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step48114
  decide +kernel

theorem step98394 : Forces 13 101 10 [2,4,0,1,0,0,7,0,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step98395 : Forces 13 101 10 [2,4,9,1,0,0,7,0,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step98396 : Forces 13 101 10 [2,4,0,1,9,0,7,0,0,0,5,3] [] Required := by
  refine priced 9999 [(370,p 0x32cb2520e4c831441882c518828c2),(741,p 0x32caa4a0e44831439882c518828c2),(370,p 0x154c8420318c)] ?_
  decide +kernel

theorem step164295 : Forces 13 101 11 [2,4,0,1,0,9,7,0,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step164296 : Forces 13 101 11 [2,4,10,1,0,9,7,0,0,0,5,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step164297 : Forces 13 101 11 [2,4,0,1,10,9,7,0,0,0,5,3] [] Required := by
  refine priced 10002 [(385,p 0x196572507128308414420834618830c2),(384,p 0x6594c941c420c2c518820c2),(385,p 0x6574c841c420c24418820c2),(2692,p 0xaa64210)] ?_
  decide +kernel

theorem step251299 : Forces 13 101 12 [2,4,0,1,0,9,7,10,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251300 : Forces 13 101 12 [2,4,11,1,0,9,7,10,0,0,5,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step251301 : Forces 13 101 12 [2,4,0,1,11,9,7,10,0,0,5,3] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step347901 : Forces 13 101 13 [2,4,0,1,0,9,7,10,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347902 : Forces 13 101 13 [2,4,12,1,0,9,7,10,11,0,5,3] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step347903 : Forces 13 101 13 [2,4,0,1,12,9,7,10,11,0,5,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step347904 : Forces 13 101 13 [2,4,0,1,0,9,7,10,11,12,5,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step251302 : Forces 13 101 12 [2,4,0,1,0,9,7,10,11,0,5,3] [] Required := by
  refine splitGap ?_ step347901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347902⟩, True.intro⟩, step347903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251303 : Forces 13 101 12 [2,4,0,1,0,9,7,10,0,11,5,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step164298 : Forces 13 101 11 [2,4,0,1,0,9,7,10,0,0,5,3] [] Required := by
  refine splitGap ?_ step251299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251300⟩, True.intro⟩, step251301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251302⟩, step251303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251304 : Forces 13 101 12 [2,4,0,1,0,9,7,0,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step251305 : Forces 13 101 12 [2,4,11,1,0,9,7,0,10,0,5,3] [] Required := by
  refine collision 1 4 5 7 16 ?_
  decide +kernel

theorem step251306 : Forces 13 101 12 [2,4,0,1,11,9,7,0,10,0,5,3] [] Required := by
  refine priced 10002 [(417,p 0xc98a499290712830841442082c518828c2),(625,p 0x32629254941c420c2c518820c2),(208,p 0x32629254941c420c24418820c2)] ?_
  decide +kernel

theorem step347905 : Forces 13 101 13 [2,4,0,1,0,9,7,11,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347906 : Forces 13 101 13 [2,4,12,1,0,9,7,11,10,0,5,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step347907 : Forces 13 101 13 [2,4,0,1,12,9,7,11,10,0,5,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step347908 : Forces 13 101 13 [2,4,0,1,0,9,7,11,10,12,5,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step251307 : Forces 13 101 12 [2,4,0,1,0,9,7,11,10,0,5,3] [] Required := by
  refine splitGap ?_ step347905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347906⟩, True.intro⟩, step347907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251308 : Forces 13 101 12 [2,4,0,1,0,9,7,0,10,11,5,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step164299 : Forces 13 101 11 [2,4,0,1,0,9,7,0,10,0,5,3] [] Required := by
  refine splitGap ?_ step251304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251305⟩, True.intro⟩, step251306⟩, True.intro⟩, True.intro⟩, step251307⟩, True.intro⟩, step251308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251309 : Forces 13 101 12 [2,4,0,1,0,9,7,0,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step251310 : Forces 13 101 12 [2,4,11,1,0,9,7,0,0,10,5,3] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step251311 : Forces 13 101 12 [2,4,0,1,11,9,7,0,0,10,5,3] [] Required := by
  refine priced 10002 [(1667,p 0x194c941c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step251312 : Forces 13 101 12 [2,4,0,1,0,9,7,11,0,10,5,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step251313 : Forces 13 101 12 [2,4,0,1,0,9,7,0,11,10,5,3] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step164300 : Forces 13 101 11 [2,4,0,1,0,9,7,0,0,10,5,3] [] Required := by
  refine splitGap ?_ step251309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251310⟩, True.intro⟩, step251311⟩, True.intro⟩, True.intro⟩, step251312⟩, step251313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98397 : Forces 13 101 10 [2,4,0,1,0,9,7,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step164295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164296⟩, True.intro⟩, step164297⟩, True.intro⟩, True.intro⟩, step164298⟩, step164299⟩, step164300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164301 : Forces 13 101 11 [2,4,0,1,0,0,7,9,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step164302 : Forces 13 101 11 [2,4,10,1,0,0,7,9,0,0,5,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step164303 : Forces 13 101 11 [2,4,0,1,10,0,7,9,0,0,5,3] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step251314 : Forces 13 101 12 [2,4,0,1,0,10,7,9,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251315 : Forces 13 101 12 [2,4,11,1,0,10,7,9,0,0,5,3] [] Required := by
  refine collision 1 4 6 8 16 ?_
  decide +kernel

theorem step251316 : Forces 13 101 12 [2,4,0,1,11,10,7,9,0,0,5,3] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step347909 : Forces 13 101 13 [2,4,0,1,0,10,7,9,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347910 : Forces 13 101 13 [2,4,12,1,0,10,7,9,11,0,5,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step347911 : Forces 13 101 13 [2,4,0,1,12,10,7,9,11,0,5,3] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step347912 : Forces 13 101 13 [2,4,0,1,0,10,7,9,11,12,5,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step251317 : Forces 13 101 12 [2,4,0,1,0,10,7,9,11,0,5,3] [] Required := by
  refine splitGap ?_ step347909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347910⟩, True.intro⟩, step347911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251318 : Forces 13 101 12 [2,4,0,1,0,10,7,9,0,11,5,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step164304 : Forces 13 101 11 [2,4,0,1,0,10,7,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step251314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251315⟩, True.intro⟩, step251316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251317⟩, step251318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251319 : Forces 13 101 12 [2,4,0,1,0,0,7,9,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step251320 : Forces 13 101 12 [2,4,11,1,0,0,7,9,10,0,5,3] [] Required := by
  refine collision 1 4 6 8 16 ?_
  decide +kernel

theorem step251321 : Forces 13 101 12 [2,4,0,1,11,0,7,9,10,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step347913 : Forces 13 101 13 [2,4,0,1,0,11,7,9,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347914 : Forces 13 101 13 [2,4,12,1,0,11,7,9,10,0,5,3] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step347915 : Forces 13 101 13 [2,4,0,1,12,11,7,9,10,0,5,3] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step347916 : Forces 13 101 13 [2,4,0,1,0,11,7,9,10,12,5,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step251322 : Forces 13 101 12 [2,4,0,1,0,11,7,9,10,0,5,3] [] Required := by
  refine splitGap ?_ step347913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347914⟩, True.intro⟩, step347915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251323 : Forces 13 101 12 [2,4,0,1,0,0,7,9,10,11,5,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step164305 : Forces 13 101 11 [2,4,0,1,0,0,7,9,10,0,5,3] [] Required := by
  refine splitGap ?_ step251319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251320⟩, True.intro⟩, step251321⟩, step251322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251324 : Forces 13 101 12 [2,4,0,1,0,0,7,9,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step251325 : Forces 13 101 12 [2,4,11,1,0,0,7,9,0,10,5,3] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step251326 : Forces 13 101 12 [2,4,0,1,11,0,7,9,0,10,5,3] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831441882c518828c2),(370,p 0x64a4a04a4e44731439882c518828c2),(741,p 0x318c)] ?_
  decide +kernel

theorem step251327 : Forces 13 101 12 [2,4,0,1,0,11,7,9,0,10,5,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step251328 : Forces 13 101 12 [2,4,0,1,0,0,7,9,11,10,5,3] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step164306 : Forces 13 101 11 [2,4,0,1,0,0,7,9,0,10,5,3] [] Required := by
  refine splitGap ?_ step251324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251325⟩, True.intro⟩, step251326⟩, step251327⟩, True.intro⟩, True.intro⟩, step251328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98398 : Forces 13 101 10 [2,4,0,1,0,0,7,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step164301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164302⟩, True.intro⟩, step164303⟩, step164304⟩, True.intro⟩, True.intro⟩, step164305⟩, step164306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164307 : Forces 13 101 11 [2,4,0,1,0,0,7,0,9,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step164308 : Forces 13 101 11 [2,4,10,1,0,0,7,0,9,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step164309 : Forces 13 101 11 [2,4,0,1,10,0,7,0,9,0,5,3] [] Required := by
  refine priced 17 [(1,p 0x19314932520e4c831439882c518828c2),(1,p 0x1931492a4a0e44731439882c518820c2)] ?_
  decide +kernel

theorem step251329 : Forces 13 101 12 [2,4,0,1,0,10,7,0,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step251330 : Forces 13 101 12 [2,4,11,1,0,10,7,0,9,0,5,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step251331 : Forces 13 101 12 [2,4,0,1,11,10,7,0,9,0,5,3] [] Required := by
  refine priced 10002 [(417,p 0xc98a499290712830841442082c518828c2),(625,p 0x32629254941c420c2c518820c2),(208,p 0x32629254941c420c24418820c2)] ?_
  decide +kernel

theorem step347917 : Forces 13 101 13 [2,4,0,1,0,10,7,11,9,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347918 : Forces 13 101 13 [2,4,12,1,0,10,7,11,9,0,5,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step347919 : Forces 13 101 13 [2,4,0,1,12,10,7,11,9,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step347920 : Forces 13 101 13 [2,4,0,1,0,10,7,11,9,12,5,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step251332 : Forces 13 101 12 [2,4,0,1,0,10,7,11,9,0,5,3] [] Required := by
  refine splitGap ?_ step347917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347918⟩, True.intro⟩, step347919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251333 : Forces 13 101 12 [2,4,0,1,0,10,7,0,9,11,5,3] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step164310 : Forces 13 101 11 [2,4,0,1,0,10,7,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step251329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251330⟩, True.intro⟩, step251331⟩, True.intro⟩, True.intro⟩, step251332⟩, True.intro⟩, step251333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251334 : Forces 13 101 12 [2,4,0,1,0,0,7,10,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step251335 : Forces 13 101 12 [2,4,11,1,0,0,7,10,9,0,5,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step251336 : Forces 13 101 12 [2,4,0,1,11,0,7,10,9,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step347921 : Forces 13 101 13 [2,4,0,1,0,11,7,10,9,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347922 : Forces 13 101 13 [2,4,12,1,0,11,7,10,9,0,5,3] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step347923 : Forces 13 101 13 [2,4,0,1,12,11,7,10,9,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step347924 : Forces 13 101 13 [2,4,0,1,0,11,7,10,9,12,5,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step251337 : Forces 13 101 12 [2,4,0,1,0,11,7,10,9,0,5,3] [] Required := by
  refine splitGap ?_ step347921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347922⟩, True.intro⟩, step347923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251338 : Forces 13 101 12 [2,4,0,1,0,0,7,10,9,11,5,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step164311 : Forces 13 101 11 [2,4,0,1,0,0,7,10,9,0,5,3] [] Required := by
  refine splitGap ?_ step251334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251335⟩, True.intro⟩, step251336⟩, step251337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164312 : Forces 13 101 11 [2,4,0,1,0,0,7,0,9,10,5,3] [] Required := by
  refine priced 10003 [(476,p 0x64a41c89e39482c518820c2),(238,p 0x54941c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step98399 : Forces 13 101 10 [2,4,0,1,0,0,7,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step164307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164308⟩, True.intro⟩, step164309⟩, step164310⟩, True.intro⟩, step164311⟩, True.intro⟩, step164312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164313 : Forces 13 101 11 [2,4,0,1,0,0,7,0,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step164314 : Forces 13 101 11 [2,4,10,1,0,0,7,0,0,9,5,3] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step164315 : Forces 13 101 11 [2,4,0,1,10,0,7,0,0,9,5,3] [] Required := by
  refine priced 25 [(1,p 0xcb2520e4c831441882c518828c2),(2,p 0xcaa4a0e44731439882c518820c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step164316 : Forces 13 101 11 [2,4,0,1,0,10,7,0,0,9,5,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step164317 : Forces 13 101 11 [2,4,0,1,0,0,7,10,0,9,5,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step164318 : Forces 13 101 11 [2,4,0,1,0,0,7,0,10,9,5,3] [] Required := by
  refine priced 10003 [(476,p 0x64a41c89e39482c518820c2),(238,p 0x54941c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step98400 : Forces 13 101 10 [2,4,0,1,0,0,7,0,0,9,5,3] [] Required := by
  refine splitGap ?_ step164313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164314⟩, True.intro⟩, step164315⟩, step164316⟩, True.intro⟩, step164317⟩, step164318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48115 : Forces 13 101 9 [2,4,0,1,0,0,7,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step98394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98395⟩, True.intro⟩, step98396⟩, step98397⟩, True.intro⟩, step98398⟩, step98399⟩, step98400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21027 : Forces 13 101 8 [2,4,0,1,0,0,7,0,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step48115
  decide +kernel

end Pure13L101
