import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43305 : Forces 13 101 9 [1,0,6,7,0,0,0,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a2394814a3162882),(1,p 0x3262924d344f18a4122082),(1,p 0x62944d13cd14a40e1882)] ?_
  decide +kernel

theorem step43306 : Forces 13 101 9 [1,8,6,7,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(370,p 0x3262925534cf18a40c51852882942),(1482,p 0xc96a4934cf3452902946),(741,p 0x2679a294a),(740,p 0x1e318c)] ?_
  decide +kernel

theorem step43307 : Forces 13 101 9 [1,0,6,7,8,0,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(417,p 0x3262926534c8314398818c3162882),(416,p 0x3262925d34c7314398818c3162882),(417,p 0x1931492a99e398a18c4162882)] ?_
  decide +kernel

theorem step90003 : Forces 13 101 10 [1,0,6,7,0,8,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e622394814a3162882),(1,p 0x19314926990730f18a4122082),(1,p 0x314a2688e730d14a40e1882)] ?_
  decide +kernel

theorem step90004 : Forces 13 101 10 [1,9,6,7,0,8,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0x1931492a992730f18a40c51852882942),(1053,p 0x64c5249a641cc3462902946),(1053,p 0x2239ce)] ?_
  decide +kernel

theorem step90005 : Forces 13 101 10 [1,0,6,7,9,8,0,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step90006 : Forces 13 101 10 [1,0,6,7,0,8,9,0,4,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x1931492a4a0e25061e314818a3122082),(3,p 0x193149264a0e25061e314818a3122082),(2,p 0x193149264a0e25061e314814a3122082),(1,p 0xc98a493250710830d14a4122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step90007 : Forces 13 101 10 [1,0,6,7,0,8,0,9,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step90008 : Forces 13 101 10 [1,0,6,7,0,8,0,0,4,9,3,2] [] Required := by
  refine collision 2 4 8 10 13 ?_
  decide +kernel

theorem step43308 : Forces 13 101 9 [1,0,6,7,0,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90004⟩, True.intro⟩, True.intro⟩, step90005⟩, True.intro⟩, step90006⟩, step90007⟩, True.intro⟩, step90008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90009 : Forces 13 101 10 [1,0,6,7,0,0,8,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step234301 : Forces 13 101 12 [1,9,6,7,0,0,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step234302 : Forces 13 101 12 [1,9,6,7,11,0,8,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step329583 : Forces 13 101 13 [1,9,6,7,0,11,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step329584 : Forces 13 101 13 [1,9,6,7,12,11,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step329585 : Forces 13 101 13 [1,9,6,7,0,11,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329586 : Forces 13 101 13 [1,9,6,7,0,11,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234303 : Forces 13 101 12 [1,9,6,7,0,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329584⟩, True.intro⟩, True.intro⟩, step329585⟩, True.intro⟩, step329586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234304 : Forces 13 101 12 [1,9,6,7,0,0,8,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step234305 : Forces 13 101 12 [1,9,6,7,0,0,8,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step153063 : Forces 13 101 11 [1,9,6,7,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234302⟩, step234303⟩, True.intro⟩, step234304⟩, True.intro⟩, step234305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90010 : Forces 13 101 10 [1,9,6,7,0,0,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153063
  decide +kernel

theorem step90011 : Forces 13 101 10 [1,0,6,7,9,0,8,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step90012 : Forces 13 101 10 [1,0,6,7,0,9,8,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step90013 : Forces 13 101 10 [1,0,6,7,0,0,8,9,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step90014 : Forces 13 101 10 [1,0,6,7,0,0,8,0,4,9,3,2] [] Required := by
  refine collision 2 4 8 10 13 ?_
  decide +kernel

theorem step43309 : Forces 13 101 9 [1,0,6,7,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90010⟩, True.intro⟩, True.intro⟩, step90011⟩, step90012⟩, True.intro⟩, step90013⟩, True.intro⟩, step90014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90015 : Forces 13 101 10 [1,0,6,7,0,0,0,8,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a2394814a3162882),(1,p 0xc98a49344f18a4122082),(1,p 0x18a5113cd14a40e1882)] ?_
  decide +kernel

theorem step90016 : Forces 13 101 10 [1,9,6,7,0,0,0,8,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904d33c62902946),(2,p 0x79a294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step90017 : Forces 13 101 10 [1,0,6,7,9,0,0,8,4,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x19314918a4134c9314398818c3162882),(278,p 0x19314918a4134c8314398818c3162882),(277,p 0xc98a48c5209a6418a1cc4162882),(278,p 0xc98a48c5209a2398a18c4162882),(556,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step90018 : Forces 13 101 10 [1,0,6,7,0,9,0,8,4,0,3,2] [] Required := by
  refine priced 9998 [(357,p 0x19314918a41524e622394818a3162882),(357,p 0x19314918a41324e622314818a3162882),(357,p 0x19314918a41324e61e314818a3122082),(1072,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step153064 : Forces 13 101 11 [1,0,6,7,0,0,9,8,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step153065 : Forces 13 101 11 [1,10,6,7,0,0,9,8,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step153066 : Forces 13 101 11 [1,0,6,7,10,0,9,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step153067 : Forces 13 101 11 [1,0,6,7,0,10,9,8,4,0,3,2] [] Required := by
  refine priced 9998 [(588,p 0x64c5246290294722394818a3162882),(588,p 0x32629229481e314814a3122082),(883,p 0xa1082)] ?_
  decide +kernel

theorem step153068 : Forces 13 101 11 [1,0,6,7,0,0,9,8,4,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step90019 : Forces 13 101 10 [1,0,6,7,0,0,9,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step153064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153065⟩, True.intro⟩, True.intro⟩, step153066⟩, step153067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90020 : Forces 13 101 10 [1,0,6,7,0,0,0,8,4,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43310 : Forces 13 101 9 [1,0,6,7,0,0,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step90015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90016⟩, True.intro⟩, True.intro⟩, step90017⟩, step90018⟩, step90019⟩, True.intro⟩, True.intro⟩, step90020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43311 : Forces 13 101 9 [1,0,6,7,0,0,0,0,4,8,3,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step19361 : Forces 13 101 8 [1,0,6,7,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43306⟩, True.intro⟩, True.intro⟩, step43307⟩, step43308⟩, step43309⟩, step43310⟩, True.intro⟩, step43311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43312 : Forces 13 101 9 [1,0,6,0,7,0,0,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step153069 : Forces 13 101 11 [1,8,6,0,7,0,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step153070 : Forces 13 101 11 [1,8,6,10,7,0,0,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step234306 : Forces 13 101 12 [1,8,6,0,7,10,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step234307 : Forces 13 101 12 [1,8,6,11,7,10,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step329587 : Forces 13 101 13 [1,8,6,0,7,10,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step329588 : Forces 13 101 13 [1,8,6,12,7,10,11,0,4,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step394896 : Forces 13 101 14 [1,8,6,0,7,10,11,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step394897 : Forces 13 101 14 [1,8,6,13,7,10,11,12,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step394898 : Forces 13 101 14 [1,8,6,0,7,10,11,12,4,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step329589 : Forces 13 101 13 [1,8,6,0,7,10,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329590 : Forces 13 101 13 [1,8,6,0,7,10,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234308 : Forces 13 101 12 [1,8,6,0,7,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329589⟩, True.intro⟩, step329590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234309 : Forces 13 101 12 [1,8,6,0,7,10,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step234310 : Forces 13 101 12 [1,8,6,0,7,10,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step153071 : Forces 13 101 11 [1,8,6,0,7,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234307⟩, True.intro⟩, True.intro⟩, step234308⟩, step234309⟩, True.intro⟩, step234310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234311 : Forces 13 101 12 [1,8,6,0,7,0,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step234312 : Forces 13 101 12 [1,8,6,11,7,0,10,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step329591 : Forces 13 101 13 [1,8,6,0,7,11,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step329592 : Forces 13 101 13 [1,8,6,12,7,11,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step394899 : Forces 13 101 14 [1,8,6,0,7,11,10,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step394900 : Forces 13 101 14 [1,8,6,13,7,11,10,12,4,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step394901 : Forces 13 101 14 [1,8,6,0,7,11,10,12,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step329593 : Forces 13 101 13 [1,8,6,0,7,11,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329594 : Forces 13 101 13 [1,8,6,0,7,11,10,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step234313 : Forces 13 101 12 [1,8,6,0,7,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329593⟩, True.intro⟩, step329594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234314 : Forces 13 101 12 [1,8,6,0,7,0,10,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step234315 : Forces 13 101 12 [1,8,6,0,7,0,10,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step153072 : Forces 13 101 11 [1,8,6,0,7,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234312⟩, True.intro⟩, step234313⟩, True.intro⟩, step234314⟩, True.intro⟩, step234315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153073 : Forces 13 101 11 [1,8,6,0,7,0,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step153074 : Forces 13 101 11 [1,8,6,0,7,0,0,0,4,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step90021 : Forces 13 101 10 [1,8,6,0,7,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153070⟩, True.intro⟩, step153071⟩, step153072⟩, step153073⟩, True.intro⟩, step153074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43313 : Forces 13 101 9 [1,8,6,0,7,0,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90021
  decide +kernel

theorem step43314 : Forces 13 101 9 [1,0,6,8,7,0,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(417,p 0x3262926534c8314398818c3162882),(416,p 0x3262925d34c7314398818c3162882),(417,p 0x1931492a99e398a18c4162882)] ?_
  decide +kernel

theorem step90022 : Forces 13 101 10 [1,0,6,0,7,8,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step90023 : Forces 13 101 10 [1,9,6,0,7,8,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step90024 : Forces 13 101 10 [1,0,6,9,7,8,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step153075 : Forces 13 101 11 [1,0,6,0,7,8,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step153076 : Forces 13 101 11 [1,10,6,0,7,8,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step153077 : Forces 13 101 11 [1,0,6,10,7,8,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step234316 : Forces 13 101 12 [1,0,6,0,7,8,9,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step234317 : Forces 13 101 12 [1,11,6,0,7,8,9,10,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step234318 : Forces 13 101 12 [1,0,6,11,7,8,9,10,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step234319 : Forces 13 101 12 [1,0,6,0,7,8,9,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153078 : Forces 13 101 11 [1,0,6,0,7,8,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step234317⟩, True.intro⟩, step234318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153079 : Forces 13 101 11 [1,0,6,0,7,8,9,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90025 : Forces 13 101 10 [1,0,6,0,7,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153076⟩, True.intro⟩, step153077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153078⟩, True.intro⟩, step153079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153080 : Forces 13 101 11 [1,0,6,0,7,8,0,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step329595 : Forces 13 101 13 [1,10,6,0,7,8,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step329596 : Forces 13 101 13 [1,10,6,12,7,8,0,9,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step428588 : Forces 13 101 15 [1,10,6,0,7,8,12,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428589 : Forces 13 101 15 [1,10,6,14,7,8,12,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step428590 : Forces 13 101 15 [1,10,6,0,7,8,12,9,4,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step394902 : Forces 13 101 14 [1,10,6,0,7,8,12,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329597 : Forces 13 101 13 [1,10,6,0,7,8,12,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394902
  decide +kernel

theorem step329598 : Forces 13 101 13 [1,10,6,0,7,8,0,9,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234320 : Forces 13 101 12 [1,10,6,0,7,8,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329596⟩, True.intro⟩, True.intro⟩, step329597⟩, True.intro⟩, True.intro⟩, step329598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153081 : Forces 13 101 11 [1,10,6,0,7,8,0,9,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234320
  decide +kernel

theorem step153082 : Forces 13 101 11 [1,0,6,10,7,8,0,9,4,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step153083 : Forces 13 101 11 [1,0,6,0,7,8,10,9,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step153084 : Forces 13 101 11 [1,0,6,0,7,8,0,9,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90026 : Forces 13 101 10 [1,0,6,0,7,8,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153081⟩, True.intro⟩, step153082⟩, True.intro⟩, True.intro⟩, step153083⟩, True.intro⟩, True.intro⟩, step153084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90027 : Forces 13 101 10 [1,0,6,0,7,8,0,0,4,9,3,2] [] Required := by
  refine priced 10000 [(208,p 0x65930e614728f1c83162882),(973,p 0x4d11ce60e728d14830e1882),(138,p 0x4cf1ce60e728d14830e1882),(973,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step43315 : Forces 13 101 9 [1,0,6,0,7,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90023⟩, True.intro⟩, step90024⟩, True.intro⟩, True.intro⟩, step90025⟩, step90026⟩, True.intro⟩, step90027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90028 : Forces 13 101 10 [1,0,6,0,7,0,8,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step234321 : Forces 13 101 12 [1,9,6,0,7,0,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step329599 : Forces 13 101 13 [1,9,6,11,7,0,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step329600 : Forces 13 101 13 [1,9,6,11,7,12,8,0,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step329601 : Forces 13 101 13 [1,9,6,11,7,0,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329602 : Forces 13 101 13 [1,9,6,11,7,0,8,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step234322 : Forces 13 101 12 [1,9,6,11,7,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329600⟩, True.intro⟩, step329601⟩, True.intro⟩, step329602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329603 : Forces 13 101 13 [1,9,6,0,7,11,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step329604 : Forces 13 101 13 [1,9,6,12,7,11,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step329605 : Forces 13 101 13 [1,9,6,0,7,11,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329606 : Forces 13 101 13 [1,9,6,0,7,11,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234323 : Forces 13 101 12 [1,9,6,0,7,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329605⟩, True.intro⟩, step329606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234324 : Forces 13 101 12 [1,9,6,0,7,0,8,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step234325 : Forces 13 101 12 [1,9,6,0,7,0,8,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step153085 : Forces 13 101 11 [1,9,6,0,7,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234322⟩, True.intro⟩, step234323⟩, True.intro⟩, step234324⟩, True.intro⟩, step234325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90029 : Forces 13 101 10 [1,9,6,0,7,0,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153085
  decide +kernel

theorem step90030 : Forces 13 101 10 [1,0,6,9,7,0,8,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step153086 : Forces 13 101 11 [1,0,6,0,7,9,8,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step153087 : Forces 13 101 11 [1,10,6,0,7,9,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step153088 : Forces 13 101 11 [1,0,6,10,7,9,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step153089 : Forces 13 101 11 [1,0,6,0,7,9,8,10,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step153090 : Forces 13 101 11 [1,0,6,0,7,9,8,0,4,10,3,2] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step90031 : Forces 13 101 10 [1,0,6,0,7,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153087⟩, True.intro⟩, step153088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153089⟩, True.intro⟩, step153090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153091 : Forces 13 101 11 [1,0,6,0,7,0,8,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step153092 : Forces 13 101 11 [1,10,6,0,7,0,8,9,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step153093 : Forces 13 101 11 [1,0,6,10,7,0,8,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step153094 : Forces 13 101 11 [1,0,6,0,7,10,8,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step153095 : Forces 13 101 11 [1,0,6,0,7,0,8,9,4,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step90032 : Forces 13 101 10 [1,0,6,0,7,0,8,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153092⟩, True.intro⟩, step153093⟩, True.intro⟩, step153094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90033 : Forces 13 101 10 [1,0,6,0,7,0,8,0,4,9,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step43316 : Forces 13 101 9 [1,0,6,0,7,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90029⟩, True.intro⟩, step90030⟩, True.intro⟩, step90031⟩, True.intro⟩, step90032⟩, True.intro⟩, step90033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90034 : Forces 13 101 10 [1,0,6,0,7,0,0,8,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step234326 : Forces 13 101 12 [1,9,6,0,7,0,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step234327 : Forces 13 101 12 [1,9,6,11,7,0,0,8,4,0,3,2] [] Required := by
  refine priced 9999 [(1111,p 0x19314918a4134c73143188),(2222,p 0x1e318c)] ?_
  decide +kernel

theorem step394903 : Forces 13 101 14 [1,9,6,0,7,11,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step394904 : Forces 13 101 14 [1,9,6,13,7,11,0,8,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step428591 : Forces 13 101 15 [1,9,6,0,7,11,13,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428592 : Forces 13 101 15 [1,9,6,14,7,11,13,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step428593 : Forces 13 101 15 [1,9,6,0,7,11,13,8,4,14,3,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step394905 : Forces 13 101 14 [1,9,6,0,7,11,13,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394906 : Forces 13 101 14 [1,9,6,0,7,11,0,8,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step329607 : Forces 13 101 13 [1,9,6,0,7,11,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394904⟩, True.intro⟩, True.intro⟩, step394905⟩, True.intro⟩, True.intro⟩, step394906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234328 : Forces 13 101 12 [1,9,6,0,7,11,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329607
  decide +kernel

theorem step394907 : Forces 13 101 14 [1,9,6,0,7,0,11,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step394908 : Forces 13 101 14 [1,9,6,13,7,0,11,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step428594 : Forces 13 101 15 [1,9,6,0,7,13,11,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428595 : Forces 13 101 15 [1,9,6,14,7,13,11,8,4,0,3,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step428596 : Forces 13 101 15 [1,9,6,0,7,13,11,8,4,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step394909 : Forces 13 101 14 [1,9,6,0,7,13,11,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394910 : Forces 13 101 14 [1,9,6,0,7,0,11,8,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step329608 : Forces 13 101 13 [1,9,6,0,7,0,11,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394908⟩, True.intro⟩, step394909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234329 : Forces 13 101 12 [1,9,6,0,7,0,11,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329608
  decide +kernel

theorem step234330 : Forces 13 101 12 [1,9,6,0,7,0,0,8,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step153096 : Forces 13 101 11 [1,9,6,0,7,0,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234327⟩, True.intro⟩, step234328⟩, step234329⟩, True.intro⟩, True.intro⟩, step234330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90035 : Forces 13 101 10 [1,9,6,0,7,0,0,8,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153096
  decide +kernel

theorem step90036 : Forces 13 101 10 [1,0,6,9,7,0,0,8,4,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x19314918a4134c9314398818c3162882),(278,p 0x19314918a4134c8314398818c3162882),(277,p 0xc98a48c5209a6418a1cc4162882),(278,p 0xc98a48c5209a2398a18c4162882),(556,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step153097 : Forces 13 101 11 [1,0,6,0,7,9,0,8,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step153098 : Forces 13 101 11 [1,10,6,0,7,9,0,8,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step153099 : Forces 13 101 11 [1,0,6,10,7,9,0,8,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step153100 : Forces 13 101 11 [1,0,6,0,7,9,10,8,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step153101 : Forces 13 101 11 [1,0,6,0,7,9,0,8,4,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step90037 : Forces 13 101 10 [1,0,6,0,7,9,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step153097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153098⟩, True.intro⟩, step153099⟩, True.intro⟩, True.intro⟩, step153100⟩, True.intro⟩, True.intro⟩, step153101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90038 : Forces 13 101 10 [1,0,6,0,7,0,9,8,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step90039 : Forces 13 101 10 [1,0,6,0,7,0,0,8,4,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43317 : Forces 13 101 9 [1,0,6,0,7,0,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step90034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90035⟩, True.intro⟩, step90036⟩, True.intro⟩, step90037⟩, step90038⟩, True.intro⟩, True.intro⟩, step90039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43318 : Forces 13 101 9 [1,0,6,0,7,0,0,0,4,8,3,2] [] Required := by
  refine priced 10002 [(417,p 0xcb2890628f1883162882),(1041,p 0x9a278c628b14830e1882),(625,p 0x2689e318a14840e1882)] ?_
  decide +kernel

theorem step19362 : Forces 13 101 8 [1,0,6,0,7,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43313⟩, True.intro⟩, step43314⟩, True.intro⟩, step43315⟩, step43316⟩, step43317⟩, True.intro⟩, step43318⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
