import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43341 : Forces 13 101 9 [1,0,7,6,0,0,0,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a2394814a3162882),(1,p 0x3262924d344f18a4122082),(1,p 0x62944d13cd14a40e1882)] ?_
  decide +kernel

theorem step43342 : Forces 13 101 9 [1,8,7,6,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xc98a4934cf3462902946),(1666,p 0x2679a294a),(1667,p 0x1e318c)] ?_
  decide +kernel

theorem step43343 : Forces 13 101 9 [1,0,7,6,8,0,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(417,p 0x3262926534c8314398818c3162882),(416,p 0x3262925d34c7314398818c3162882),(417,p 0x1931492a99e398a18c4162882)] ?_
  decide +kernel

theorem step90121 : Forces 13 101 10 [1,0,7,6,0,8,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e622394814a3162882),(1,p 0x19314926990730f18a4122082),(1,p 0x314a2688e730d14a40e1882)] ?_
  decide +kernel

theorem step90122 : Forces 13 101 10 [1,9,7,6,0,8,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0x1931492a992730f18a40c51852882942),(1053,p 0x64c5249a641cc3462902946),(1053,p 0x2239ce)] ?_
  decide +kernel

theorem step90123 : Forces 13 101 10 [1,0,7,6,9,8,0,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step90124 : Forces 13 101 10 [1,0,7,6,0,8,9,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step90125 : Forces 13 101 10 [1,0,7,6,0,8,0,9,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step90126 : Forces 13 101 10 [1,0,7,6,0,8,0,0,4,9,3,2] [] Required := by
  refine collision 2 4 8 10 13 ?_
  decide +kernel

theorem step43344 : Forces 13 101 9 [1,0,7,6,0,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90122⟩, True.intro⟩, True.intro⟩, step90123⟩, True.intro⟩, step90124⟩, step90125⟩, True.intro⟩, step90126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90127 : Forces 13 101 10 [1,0,7,6,0,0,8,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step234484 : Forces 13 101 12 [1,9,7,6,0,0,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step234485 : Forces 13 101 12 [1,9,7,6,11,0,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step329820 : Forces 13 101 13 [1,9,7,6,0,11,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step329821 : Forces 13 101 13 [1,9,7,6,12,11,8,0,4,0,3,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step329822 : Forces 13 101 13 [1,9,7,6,0,11,8,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step329823 : Forces 13 101 13 [1,9,7,6,0,11,8,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234486 : Forces 13 101 12 [1,9,7,6,0,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329821⟩, True.intro⟩, True.intro⟩, step329822⟩, True.intro⟩, step329823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234487 : Forces 13 101 12 [1,9,7,6,0,0,8,11,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step234488 : Forces 13 101 12 [1,9,7,6,0,0,8,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153240 : Forces 13 101 11 [1,9,7,6,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234485⟩, step234486⟩, True.intro⟩, step234487⟩, True.intro⟩, step234488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90128 : Forces 13 101 10 [1,9,7,6,0,0,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153240
  decide +kernel

theorem step90129 : Forces 13 101 10 [1,0,7,6,9,0,8,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step90130 : Forces 13 101 10 [1,0,7,6,0,9,8,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step90131 : Forces 13 101 10 [1,0,7,6,0,0,8,9,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step90132 : Forces 13 101 10 [1,0,7,6,0,0,8,0,4,9,3,2] [] Required := by
  refine collision 2 4 8 10 13 ?_
  decide +kernel

theorem step43345 : Forces 13 101 9 [1,0,7,6,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90128⟩, True.intro⟩, True.intro⟩, step90129⟩, step90130⟩, True.intro⟩, step90131⟩, True.intro⟩, step90132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90133 : Forces 13 101 10 [1,0,7,6,0,0,0,8,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a2394814a3162882),(1,p 0xc98a49344f18a4122082),(1,p 0x18a5113cd14a40e1882)] ?_
  decide +kernel

theorem step90134 : Forces 13 101 10 [1,9,7,6,0,0,0,8,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154d118a40c51852882942),(527,p 0x64c52462904d33462902946),(2105,p 0x79a294a)] ?_
  decide +kernel

theorem step90135 : Forces 13 101 10 [1,0,7,6,9,0,0,8,4,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x19314918a4134c9314398818c3162882),(278,p 0x19314918a4134c8314398818c3162882),(277,p 0xc98a48c5209a6418a1cc4162882),(278,p 0xc98a48c5209a2398a18c4162882),(556,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step90136 : Forces 13 101 10 [1,0,7,6,0,9,0,8,4,0,3,2] [] Required := by
  refine priced 5000 [(53,p 0x19314918a41524e626394818a3162882),(213,p 0x19314918a41324e622314818a3162882),(319,p 0x19314916a41324e61e314818a3122082),(479,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step153241 : Forces 13 101 11 [1,0,7,6,0,0,9,8,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step153242 : Forces 13 101 11 [1,10,7,6,0,0,9,8,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step153243 : Forces 13 101 11 [1,0,7,6,10,0,9,8,4,0,3,2] [] Required := by
  refine priced 10000 [(882,p 0xc98a48c520528e4c8314398818c3162882),(294,p 0xc94a48f18c5122082),(295,p 0x18c60e1882)] ?_
  decide +kernel

theorem step153244 : Forces 13 101 11 [1,0,7,6,0,10,9,8,4,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x326292314822394818a3162882),(869,p 0x32629229481e314814a3122082),(653,p 0xa1082)] ?_
  decide +kernel

theorem step153245 : Forces 13 101 11 [1,0,7,6,0,0,9,8,4,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step90137 : Forces 13 101 10 [1,0,7,6,0,0,9,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step153241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153242⟩, True.intro⟩, True.intro⟩, step153243⟩, step153244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90138 : Forces 13 101 10 [1,0,7,6,0,0,0,8,4,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43346 : Forces 13 101 9 [1,0,7,6,0,0,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step90133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90134⟩, True.intro⟩, True.intro⟩, step90135⟩, step90136⟩, step90137⟩, True.intro⟩, True.intro⟩, step90138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43347 : Forces 13 101 9 [1,0,7,6,0,0,0,0,4,8,3,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step19369 : Forces 13 101 8 [1,0,7,6,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43342⟩, True.intro⟩, True.intro⟩, step43343⟩, step43344⟩, step43345⟩, step43346⟩, True.intro⟩, step43347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43348 : Forces 13 101 9 [1,0,0,6,7,0,0,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca699062873105962882),(1,p 0x64c5249a688e62863104922082),(1,p 0x62944d13c631438e1882)] ?_
  decide +kernel

theorem step153246 : Forces 13 101 11 [1,8,0,6,7,0,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step153247 : Forces 13 101 11 [1,8,10,6,7,0,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step234489 : Forces 13 101 12 [1,8,0,6,7,10,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step234490 : Forces 13 101 12 [1,8,11,6,7,10,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step329824 : Forces 13 101 13 [1,8,0,6,7,10,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329825 : Forces 13 101 13 [1,8,12,6,7,10,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step329826 : Forces 13 101 13 [1,8,0,6,7,10,11,12,4,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step329827 : Forces 13 101 13 [1,8,0,6,7,10,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234491 : Forces 13 101 12 [1,8,0,6,7,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329826⟩, True.intro⟩, step329827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329828 : Forces 13 101 13 [1,8,0,6,7,10,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329829 : Forces 13 101 13 [1,8,12,6,7,10,0,11,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730739439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step329830 : Forces 13 101 13 [1,8,0,6,7,10,12,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step329831 : Forces 13 101 13 [1,8,0,6,7,10,0,11,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234492 : Forces 13 101 12 [1,8,0,6,7,10,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329830⟩, True.intro⟩, True.intro⟩, step329831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234493 : Forces 13 101 12 [1,8,0,6,7,10,0,0,4,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x133c739820c6)] ?_
  decide +kernel

theorem step153248 : Forces 13 101 11 [1,8,0,6,7,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234491⟩, step234492⟩, True.intro⟩, step234493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234494 : Forces 13 101 12 [1,8,0,6,7,0,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step234495 : Forces 13 101 12 [1,8,11,6,7,0,10,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step329832 : Forces 13 101 13 [1,8,0,6,7,11,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329833 : Forces 13 101 13 [1,8,12,6,7,11,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step428636 : Forces 13 101 15 [1,8,0,6,7,11,10,12,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428637 : Forces 13 101 15 [1,8,14,6,7,11,10,12,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step428638 : Forces 13 101 15 [1,8,0,6,7,11,10,12,4,14,3,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step395002 : Forces 13 101 14 [1,8,0,6,7,11,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step428636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329834 : Forces 13 101 13 [1,8,0,6,7,11,10,12,4,0,3,2] [] Required := by
  refine advance 3 5 ?_ step395002
  decide +kernel

theorem step329835 : Forces 13 101 13 [1,8,0,6,7,11,10,0,4,12,3,2] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step234496 : Forces 13 101 12 [1,8,0,6,7,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329834⟩, True.intro⟩, step329835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329836 : Forces 13 101 13 [1,8,0,6,7,0,10,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step329837 : Forces 13 101 13 [1,8,12,6,7,0,10,11,4,0,3,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step329838 : Forces 13 101 13 [1,8,0,6,7,12,10,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step329839 : Forces 13 101 13 [1,8,0,6,7,0,10,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234497 : Forces 13 101 12 [1,8,0,6,7,0,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329837⟩, True.intro⟩, True.intro⟩, step329838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234498 : Forces 13 101 12 [1,8,0,6,7,0,10,0,4,11,3,2] [] Required := by
  refine priced 10000 [(769,p 0x2a4a0e3c731431882c418820c2),(1539,p 0x4a103c631420c6),(1538,p 0x12840631818c6)] ?_
  decide +kernel

theorem step153249 : Forces 13 101 11 [1,8,0,6,7,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234495⟩, True.intro⟩, True.intro⟩, step234496⟩, True.intro⟩, step234497⟩, True.intro⟩, step234498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234499 : Forces 13 101 12 [1,8,0,6,7,0,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step234500 : Forces 13 101 12 [1,8,11,6,7,0,0,10,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482698e62873103186)] ?_
  decide +kernel

theorem step329840 : Forces 13 101 13 [1,8,0,6,7,11,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329841 : Forces 13 101 13 [1,8,12,6,7,11,0,10,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step329842 : Forces 13 101 13 [1,8,0,6,7,11,12,10,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step329843 : Forces 13 101 13 [1,8,0,6,7,11,0,10,4,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step234501 : Forces 13 101 12 [1,8,0,6,7,11,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329842⟩, True.intro⟩, True.intro⟩, step329843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329844 : Forces 13 101 13 [1,8,0,6,7,0,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step329845 : Forces 13 101 13 [1,8,12,6,7,0,11,10,4,0,3,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step329846 : Forces 13 101 13 [1,8,0,6,7,12,11,10,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step329847 : Forces 13 101 13 [1,8,0,6,7,0,11,10,4,12,3,2] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step234502 : Forces 13 101 12 [1,8,0,6,7,0,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329845⟩, True.intro⟩, True.intro⟩, step329846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234503 : Forces 13 101 12 [1,8,0,6,7,0,0,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153250 : Forces 13 101 11 [1,8,0,6,7,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234500⟩, True.intro⟩, True.intro⟩, step234501⟩, step234502⟩, True.intro⟩, True.intro⟩, step234503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153251 : Forces 13 101 11 [1,8,0,6,7,0,0,0,4,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step90139 : Forces 13 101 10 [1,8,0,6,7,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153247⟩, True.intro⟩, True.intro⟩, step153248⟩, step153249⟩, step153250⟩, True.intro⟩, step153251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43349 : Forces 13 101 9 [1,8,0,6,7,0,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90139
  decide +kernel

theorem step43350 : Forces 13 101 9 [1,0,8,6,7,0,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(417,p 0x3262926534c8314398818c3162882),(416,p 0x3262925d34c7314398818c3162882),(417,p 0x1931492a99e398a18c4162882)] ?_
  decide +kernel

theorem step90140 : Forces 13 101 10 [1,0,0,6,7,8,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step234504 : Forces 13 101 12 [1,9,0,6,7,8,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step234505 : Forces 13 101 12 [1,9,11,6,7,8,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step329848 : Forces 13 101 13 [1,9,0,6,7,8,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329849 : Forces 13 101 13 [1,9,12,6,7,8,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step329850 : Forces 13 101 13 [1,9,0,6,7,8,11,12,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520528e34518828c2),(625,p 0x64c524629034518828c2),(313,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step329851 : Forces 13 101 13 [1,9,0,6,7,8,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step234506 : Forces 13 101 12 [1,9,0,6,7,8,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329850⟩, True.intro⟩, step329851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234507 : Forces 13 101 12 [1,9,0,6,7,8,0,11,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step234508 : Forces 13 101 12 [1,9,0,6,7,8,0,0,4,11,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step153252 : Forces 13 101 11 [1,9,0,6,7,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234506⟩, step234507⟩, True.intro⟩, step234508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90141 : Forces 13 101 10 [1,9,0,6,7,8,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153252
  decide +kernel

theorem step90142 : Forces 13 101 10 [1,0,9,6,7,8,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step153253 : Forces 13 101 11 [1,0,0,6,7,8,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a49925071283084145962882),(1,p 0x64c52499283884184922082),(1,p 0x62944c841c38e1882)] ?_
  decide +kernel

theorem step329852 : Forces 13 101 13 [1,10,0,6,7,8,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329853 : Forces 13 101 13 [1,10,12,6,7,8,9,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step329854 : Forces 13 101 13 [1,10,0,6,7,8,9,12,4,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step329855 : Forces 13 101 13 [1,10,0,6,7,8,9,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234509 : Forces 13 101 12 [1,10,0,6,7,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329854⟩, True.intro⟩, step329855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153254 : Forces 13 101 11 [1,10,0,6,7,8,9,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234509
  decide +kernel

theorem step153255 : Forces 13 101 11 [1,0,10,6,7,8,9,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step153256 : Forces 13 101 11 [1,0,0,6,7,8,9,10,4,0,3,2] [] Required := by
  refine priced 10002 [(247,p 0x19314918a40c51c69a3082),(123,p 0xc98a48c52069a3082),(247,p 0xc98a48c5206962882),(618,p 0x64c52458e1882)] ?_
  decide +kernel

theorem step153257 : Forces 13 101 11 [1,0,0,6,7,8,9,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90143 : Forces 13 101 10 [1,0,0,6,7,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153254⟩, step153255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153256⟩, True.intro⟩, step153257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90144 : Forces 13 101 10 [1,0,0,6,7,8,0,9,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step90145 : Forces 13 101 10 [1,0,0,6,7,8,0,0,4,9,3,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step43351 : Forces 13 101 9 [1,0,0,6,7,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90141⟩, step90142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90143⟩, step90144⟩, True.intro⟩, step90145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90146 : Forces 13 101 10 [1,0,0,6,7,0,8,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step234510 : Forces 13 101 12 [1,9,0,6,7,0,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step234511 : Forces 13 101 12 [1,9,11,6,7,0,8,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629264941c98e62873103186)] ?_
  decide +kernel

theorem step329856 : Forces 13 101 13 [1,9,0,6,7,11,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329857 : Forces 13 101 13 [1,9,12,6,7,11,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step329858 : Forces 13 101 13 [1,9,0,6,7,11,8,12,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step329859 : Forces 13 101 13 [1,9,0,6,7,11,8,0,4,12,3,2] [] Required := by
  refine collision 5 7 8 11 19 ?_
  decide +kernel

theorem step234512 : Forces 13 101 12 [1,9,0,6,7,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329858⟩, True.intro⟩, step329859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234513 : Forces 13 101 12 [1,9,0,6,7,0,8,11,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c8314398834518828c2)] ?_
  decide +kernel

theorem step234514 : Forces 13 101 12 [1,9,0,6,7,0,8,0,4,11,3,2] [] Required := by
  refine priced 10000 [(769,p 0x2a4a0e3c731431882c418820c2),(1539,p 0x4a103c631420c6),(1538,p 0x12840631818c6)] ?_
  decide +kernel

theorem step153258 : Forces 13 101 11 [1,9,0,6,7,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234511⟩, True.intro⟩, True.intro⟩, step234512⟩, True.intro⟩, step234513⟩, True.intro⟩, step234514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90147 : Forces 13 101 10 [1,9,0,6,7,0,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153258
  decide +kernel

theorem step90148 : Forces 13 101 10 [1,0,9,6,7,0,8,0,4,0,3,2] [] Required := by
  refine priced 10002 [(461,p 0x19314932620e4c831439881cc3162882),(131,p 0xc98a495250722398a1cc4162882),(461,p 0xc98a493250722398a1cc4162882),(131,p 0xc98a493250722398a18c4162882),(263,p 0x21080a1082)] ?_
  decide +kernel

theorem step153259 : Forces 13 101 11 [1,0,0,6,7,9,8,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a49925071283084145962882),(1,p 0x64c52499283884184922082),(1,p 0x62944c841c38e1882)] ?_
  decide +kernel

theorem step329860 : Forces 13 101 13 [1,10,0,6,7,9,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329861 : Forces 13 101 13 [1,10,12,6,7,9,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 6 22 ?_
  decide +kernel

theorem step329862 : Forces 13 101 13 [1,10,0,6,7,9,8,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step329863 : Forces 13 101 13 [1,10,0,6,7,9,8,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234515 : Forces 13 101 12 [1,10,0,6,7,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329862⟩, True.intro⟩, step329863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153260 : Forces 13 101 11 [1,10,0,6,7,9,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234515
  decide +kernel

theorem step153261 : Forces 13 101 11 [1,0,10,6,7,9,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step153262 : Forces 13 101 11 [1,0,0,6,7,9,8,10,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 22 ?_
  decide +kernel

theorem step153263 : Forces 13 101 11 [1,0,0,6,7,9,8,0,4,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step90149 : Forces 13 101 10 [1,0,0,6,7,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153260⟩, step153261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153262⟩, True.intro⟩, step153263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90150 : Forces 13 101 10 [1,0,0,6,7,0,8,9,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step90151 : Forces 13 101 10 [1,0,0,6,7,0,8,0,4,9,3,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step43352 : Forces 13 101 9 [1,0,0,6,7,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90147⟩, step90148⟩, True.intro⟩, True.intro⟩, step90149⟩, True.intro⟩, step90150⟩, True.intro⟩, step90151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43353 : Forces 13 101 9 [1,0,0,6,7,0,0,8,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step43354 : Forces 13 101 9 [1,0,0,6,7,0,0,0,4,8,3,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step19370 : Forces 13 101 8 [1,0,0,6,7,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43349⟩, step43350⟩, True.intro⟩, True.intro⟩, step43351⟩, step43352⟩, step43353⟩, True.intro⟩, step43354⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
