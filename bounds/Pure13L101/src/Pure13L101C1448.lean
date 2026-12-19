import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40403 : Forces 13 101 9 [1,0,6,0,0,4,0,0,3,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step144860 : Forces 13 101 11 [1,8,6,0,0,4,0,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step144861 : Forces 13 101 11 [1,8,6,10,0,4,0,0,3,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x64c524aa649cc3c62903146)] ?_
  decide +kernel

theorem step144862 : Forces 13 101 11 [1,8,6,0,10,4,0,0,3,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step144863 : Forces 13 101 11 [1,8,6,0,0,4,10,0,3,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step223367 : Forces 13 101 12 [1,8,6,0,0,4,0,10,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step223368 : Forces 13 101 12 [1,8,6,11,0,4,0,10,3,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629229482649cc3c62903146)] ?_
  decide +kernel

theorem step223369 : Forces 13 101 12 [1,8,6,0,11,4,0,10,3,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step223370 : Forces 13 101 12 [1,8,6,0,0,4,11,10,3,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step223371 : Forces 13 101 12 [1,8,6,0,0,4,0,10,3,11,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step144864 : Forces 13 101 11 [1,8,6,0,0,4,0,10,3,0,5,2] [] Required := by
  refine splitGap ?_ step223367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223368⟩, step223369⟩, True.intro⟩, step223370⟩, True.intro⟩, True.intro⟩, step223371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144865 : Forces 13 101 11 [1,8,6,0,0,4,0,0,3,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step83898 : Forces 13 101 10 [1,8,6,0,0,4,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144861⟩, step144862⟩, True.intro⟩, step144863⟩, step144864⟩, True.intro⟩, step144865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40404 : Forces 13 101 9 [1,8,6,0,0,4,0,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step83898
  decide +kernel

theorem step40405 : Forces 13 101 9 [1,0,6,8,0,4,0,0,3,0,5,2] [] Required := by
  refine priced 9998 [(333,p 0x32629265324e61e394818a3122082),(667,p 0x32629255324e61e394818a3122082),(333,p 0x32629255324e61a314818a3122082)] ?_
  decide +kernel

theorem step83899 : Forces 13 101 10 [1,0,6,0,8,4,0,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step223372 : Forces 13 101 12 [1,9,6,0,8,4,0,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step223373 : Forces 13 101 12 [1,9,6,11,8,4,0,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step223374 : Forces 13 101 12 [1,9,6,0,8,4,11,0,3,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step386358 : Forces 13 101 14 [1,9,6,0,8,4,0,11,3,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step386359 : Forces 13 101 14 [1,9,6,13,8,4,0,11,3,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step450768 : Forces 13 101 19 [1,9,6,0,8,4,13,11,3,0,5,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450769 : Forces 13 101 19 [1,9,6,18,8,4,13,11,3,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step450770 : Forces 13 101 19 [1,9,6,0,8,4,13,11,3,18,5,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step450173 : Forces 13 101 18 [1,9,6,0,8,4,13,11,3,0,5,2] [] Required := by
  refine splitGap ?_ step450768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447974 : Forces 13 101 17 [1,9,6,0,8,4,13,11,3,0,5,2] [] Required := by
  refine advance 5 7 ?_ step450173
  decide +kernel

theorem step440738 : Forces 13 101 16 [1,9,6,0,8,4,13,11,3,0,5,2] [] Required := by
  refine advance 0 3 ?_ step447974
  decide +kernel

theorem step423418 : Forces 13 101 15 [1,9,6,0,8,4,13,11,3,0,5,2] [] Required := by
  refine advance 1 3 ?_ step440738
  decide +kernel

theorem step386360 : Forces 13 101 14 [1,9,6,0,8,4,13,11,3,0,5,2] [] Required := by
  refine advance 7 9 ?_ step423418
  decide +kernel

theorem step386361 : Forces 13 101 14 [1,9,6,0,8,4,0,11,3,13,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step316848 : Forces 13 101 13 [1,9,6,0,8,4,0,11,3,0,5,2] [] Required := by
  refine splitGap ?_ step386358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386359⟩, True.intro⟩, True.intro⟩, step386360⟩, True.intro⟩, True.intro⟩, step386361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223375 : Forces 13 101 12 [1,9,6,0,8,4,0,11,3,0,5,2] [] Required := by
  refine advance 4 6 ?_ step316848
  decide +kernel

theorem step223376 : Forces 13 101 12 [1,9,6,0,8,4,0,0,3,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step144866 : Forces 13 101 11 [1,9,6,0,8,4,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223373⟩, True.intro⟩, True.intro⟩, step223374⟩, step223375⟩, True.intro⟩, step223376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83900 : Forces 13 101 10 [1,9,6,0,8,4,0,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step144866
  decide +kernel

theorem step83901 : Forces 13 101 10 [1,0,6,9,8,4,0,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step144867 : Forces 13 101 11 [1,0,6,0,8,4,9,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step423419 : Forces 13 101 15 [1,10,6,0,8,4,9,0,3,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423420 : Forces 13 101 15 [1,10,6,14,8,4,9,0,3,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step423421 : Forces 13 101 15 [1,10,6,0,8,4,9,14,3,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step423422 : Forces 13 101 15 [1,10,6,0,8,4,9,0,3,14,5,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step386362 : Forces 13 101 14 [1,10,6,0,8,4,9,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step423419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423421⟩, True.intro⟩, step423422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316849 : Forces 13 101 13 [1,10,6,0,8,4,9,0,3,0,5,2] [] Required := by
  refine advance 5 7 ?_ step386362
  decide +kernel

theorem step223377 : Forces 13 101 12 [1,10,6,0,8,4,9,0,3,0,5,2] [] Required := by
  refine advance 4 6 ?_ step316849
  decide +kernel

theorem step144868 : Forces 13 101 11 [1,10,6,0,8,4,9,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step223377
  decide +kernel

theorem step144869 : Forces 13 101 11 [1,0,6,10,8,4,9,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step144870 : Forces 13 101 11 [1,0,6,0,8,4,9,10,3,0,5,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step144871 : Forces 13 101 11 [1,0,6,0,8,4,9,0,3,10,5,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step83902 : Forces 13 101 10 [1,0,6,0,8,4,9,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144868⟩, True.intro⟩, step144869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144870⟩, True.intro⟩, step144871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83903 : Forces 13 101 10 [1,0,6,0,8,4,0,9,3,0,5,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step83904 : Forces 13 101 10 [1,0,6,0,8,4,0,0,3,9,5,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step40406 : Forces 13 101 9 [1,0,6,0,8,4,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step83899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83900⟩, True.intro⟩, step83901⟩, True.intro⟩, True.intro⟩, step83902⟩, step83903⟩, True.intro⟩, step83904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83905 : Forces 13 101 10 [1,0,6,0,0,4,8,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step223378 : Forces 13 101 12 [1,9,6,0,0,4,8,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step223379 : Forces 13 101 12 [1,9,6,11,0,4,8,0,3,0,5,2] [] Required := by
  refine priced 10003 [(357,p 0xc98a495250712830f1ca40c51852882942),(1072,p 0x32629254941c4a0c3c62902946)] ?_
  decide +kernel

theorem step223380 : Forces 13 101 12 [1,9,6,0,11,4,8,0,3,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step386363 : Forces 13 101 14 [1,9,6,0,0,4,8,11,3,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step386364 : Forces 13 101 14 [1,9,6,13,0,4,8,11,3,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step386365 : Forces 13 101 14 [1,9,6,0,13,4,8,11,3,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149162106),(5000,p 0x2108)] ?_
  decide +kernel

theorem step386366 : Forces 13 101 14 [1,9,6,0,0,4,8,11,3,13,5,2] [] Required := by
  refine collision 5 8 8 12 23 ?_
  decide +kernel

theorem step316850 : Forces 13 101 13 [1,9,6,0,0,4,8,11,3,0,5,2] [] Required := by
  refine splitGap ?_ step386363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386364⟩, step386365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223381 : Forces 13 101 12 [1,9,6,0,0,4,8,11,3,0,5,2] [] Required := by
  refine advance 5 7 ?_ step316850
  decide +kernel

theorem step223382 : Forces 13 101 12 [1,9,6,0,0,4,8,0,3,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step144872 : Forces 13 101 11 [1,9,6,0,0,4,8,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223379⟩, step223380⟩, True.intro⟩, True.intro⟩, step223381⟩, True.intro⟩, step223382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83906 : Forces 13 101 10 [1,9,6,0,0,4,8,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step144872
  decide +kernel

theorem step83907 : Forces 13 101 10 [1,0,6,9,0,4,8,0,3,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step144873 : Forces 13 101 11 [1,0,6,0,9,4,8,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step423423 : Forces 13 101 15 [1,10,6,0,9,4,8,0,3,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423424 : Forces 13 101 15 [1,10,6,14,9,4,8,0,3,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step423425 : Forces 13 101 15 [1,10,6,0,9,4,8,14,3,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step423426 : Forces 13 101 15 [1,10,6,0,9,4,8,0,3,14,5,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step386367 : Forces 13 101 14 [1,10,6,0,9,4,8,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step423423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423425⟩, True.intro⟩, step423426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316851 : Forces 13 101 13 [1,10,6,0,9,4,8,0,3,0,5,2] [] Required := by
  refine advance 4 6 ?_ step386367
  decide +kernel

theorem step223383 : Forces 13 101 12 [1,10,6,0,9,4,8,0,3,0,5,2] [] Required := by
  refine advance 5 7 ?_ step316851
  decide +kernel

theorem step144874 : Forces 13 101 11 [1,10,6,0,9,4,8,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step223383
  decide +kernel

theorem step144875 : Forces 13 101 11 [1,0,6,10,9,4,8,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step144876 : Forces 13 101 11 [1,0,6,0,9,4,8,10,3,0,5,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step144877 : Forces 13 101 11 [1,0,6,0,9,4,8,0,3,10,5,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step83908 : Forces 13 101 10 [1,0,6,0,9,4,8,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144874⟩, True.intro⟩, step144875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144876⟩, True.intro⟩, step144877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83909 : Forces 13 101 10 [1,0,6,0,0,4,8,9,3,0,5,2] [] Required := by
  refine collision 5 7 7 9 12 ?_
  decide +kernel

theorem step83910 : Forces 13 101 10 [1,0,6,0,0,4,8,0,3,9,5,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step40407 : Forces 13 101 9 [1,0,6,0,0,4,8,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step83905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83906⟩, True.intro⟩, step83907⟩, step83908⟩, True.intro⟩, True.intro⟩, step83909⟩, True.intro⟩, step83910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83911 : Forces 13 101 10 [1,0,6,0,0,4,0,8,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step316852 : Forces 13 101 13 [1,9,6,0,0,4,0,8,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step316853 : Forces 13 101 13 [1,9,6,12,0,4,0,8,3,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xc98a48c52099273131ca40c51852882942),(3,p 0x3262922d482649cc3c62903146)] ?_
  decide +kernel

theorem step316854 : Forces 13 101 13 [1,9,6,0,12,4,0,8,3,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step316855 : Forces 13 101 13 [1,9,6,0,0,4,12,8,3,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step316856 : Forces 13 101 13 [1,9,6,0,0,4,0,8,3,12,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step223384 : Forces 13 101 12 [1,9,6,0,0,4,0,8,3,0,5,2] [] Required := by
  refine splitGap ?_ step316852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316853⟩, step316854⟩, True.intro⟩, step316855⟩, True.intro⟩, True.intro⟩, step316856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144878 : Forces 13 101 11 [1,9,6,0,0,4,0,8,3,0,5,2] [] Required := by
  refine advance 7 9 ?_ step223384
  decide +kernel

theorem step83912 : Forces 13 101 10 [1,9,6,0,0,4,0,8,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step144878
  decide +kernel

theorem step83913 : Forces 13 101 10 [1,0,6,9,0,4,0,8,3,0,5,2] [] Required := by
  refine priced 10002 [(156,p 0x19314918a41524e62641481ca31a3082),(938,p 0x19314918a41324e622314818a3122082),(469,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step83914 : Forces 13 101 10 [1,0,6,0,9,4,0,8,3,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0x19314918a41524e612728d1883162882),(727,p 0x19314918a41324e612728d1883162882),(182,p 0x19314918a41324e612728d14830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step83915 : Forces 13 101 10 [1,0,6,0,0,4,9,8,3,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0xc98a48c520528e4cd1883122082),(555,p 0x64c52452903cd1483122082),(556,p 0x529434910830e1882),(277,p 0x34910830e1882)] ?_
  decide +kernel

theorem step83916 : Forces 13 101 10 [1,0,6,0,0,4,0,8,3,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step40408 : Forces 13 101 9 [1,0,6,0,0,4,0,8,3,0,5,2] [] Required := by
  refine splitGap ?_ step83911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83912⟩, True.intro⟩, step83913⟩, step83914⟩, True.intro⟩, step83915⟩, True.intro⟩, True.intro⟩, step83916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40409 : Forces 13 101 9 [1,0,6,0,0,4,0,0,3,8,5,2] [] Required := by
  refine priced 10003 [(455,p 0xcaa49cc3cd1883122082),(795,p 0xaa239cc3cd14830e1882),(227,p 0xa9e39cc34910830e1882),(796,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step18254 : Forces 13 101 8 [1,0,6,0,0,4,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step40403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40404⟩, True.intro⟩, step40405⟩, step40406⟩, True.intro⟩, step40407⟩, step40408⟩, True.intro⟩, step40409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8434 : Forces 13 101 7 [1,0,6,0,0,4,0,0,3,0,5,2] [] Required := by
  refine advance 10 12 ?_ step18254
  decide +kernel

theorem step40410 : Forces 13 101 9 [1,0,0,6,0,4,0,0,3,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step144879 : Forces 13 101 11 [1,8,0,6,0,4,0,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step144880 : Forces 13 101 11 [1,8,10,6,0,4,0,0,3,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x64c524aa649cc3c62903146)] ?_
  decide +kernel

theorem step223385 : Forces 13 101 12 [1,8,0,6,10,4,0,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223386 : Forces 13 101 12 [1,8,11,6,10,4,0,0,3,0,5,2] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step223387 : Forces 13 101 12 [1,8,0,6,10,4,11,0,3,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step223388 : Forces 13 101 12 [1,8,0,6,10,4,0,11,3,0,5,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step223389 : Forces 13 101 12 [1,8,0,6,10,4,0,0,3,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step144881 : Forces 13 101 11 [1,8,0,6,10,4,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223387⟩, step223388⟩, True.intro⟩, step223389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144882 : Forces 13 101 11 [1,8,0,6,0,4,10,0,3,0,5,2] [] Required := by
  refine priced 9998 [(667,p 0x1931492e4a0e25061e394834418820c2),(666,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step223390 : Forces 13 101 12 [1,8,0,6,0,4,0,10,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step223391 : Forces 13 101 12 [1,8,11,6,0,4,0,10,3,0,5,2] [] Required := by
  refine priced 9999 [(435,p 0xc98a48c52099273111ca40c51852882942),(869,p 0x32629229482649cc3c62902946)] ?_
  decide +kernel

theorem step223392 : Forces 13 101 12 [1,8,0,6,11,4,0,10,3,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939441c834618830c2),(2,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step223393 : Forces 13 101 12 [1,8,0,6,0,4,11,10,3,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xc98a48c520628e29462649483c618830c2),(4,p 0x32629229481e31482c418820c2)] ?_
  decide +kernel

theorem step223394 : Forces 13 101 12 [1,8,0,6,0,4,0,10,3,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step144883 : Forces 13 101 11 [1,8,0,6,0,4,0,10,3,0,5,2] [] Required := by
  refine splitGap ?_ step223390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223391⟩, True.intro⟩, step223392⟩, True.intro⟩, step223393⟩, True.intro⟩, True.intro⟩, step223394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144884 : Forces 13 101 11 [1,8,0,6,0,4,0,0,3,10,5,2] [] Required := by
  refine priced 10000 [(526,p 0x65324e61e39482c418820c2),(1053,p 0x5531ce61e314824418820c2),(526,p 0x739c294a)] ?_
  decide +kernel

theorem step83917 : Forces 13 101 10 [1,8,0,6,0,4,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144880⟩, True.intro⟩, step144881⟩, True.intro⟩, step144882⟩, step144883⟩, True.intro⟩, step144884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40411 : Forces 13 101 9 [1,8,0,6,0,4,0,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step83917
  decide +kernel

theorem step40412 : Forces 13 101 9 [1,0,8,6,0,4,0,0,3,0,5,2] [] Required := by
  refine priced 9998 [(333,p 0x32629265324e61e394818a3122082),(667,p 0x32629255324e61e394818a3122082),(333,p 0x32629255324e61a314818a3122082)] ?_
  decide +kernel

theorem step40413 : Forces 13 101 9 [1,0,0,6,8,4,0,0,3,0,5,2] [] Required := by
  refine priced 10003 [(261,p 0x32629265928e612728939079a3082),(348,p 0x32629265324e60e72873906962882),(348,p 0x32629255320e60e72873906922082),(173,p 0xc98a4933c739848a1082)] ?_
  decide +kernel

theorem step40414 : Forces 13 101 9 [1,0,0,6,0,4,8,0,3,0,5,2] [] Required := by
  refine priced 10002 [(714,p 0x3262925c941c4a0c3c72906922082),(715,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step40415 : Forces 13 101 9 [1,0,0,6,0,4,0,8,3,0,5,2] [] Required := by
  refine priced 10001 [(417,p 0x32629231482649cc4472906962882),(416,p 0x3262922d482649cc3c72905922082),(417,p 0x32629229482649cc3c62905922082)] ?_
  decide +kernel

theorem step40416 : Forces 13 101 9 [1,0,0,6,0,4,0,0,3,8,5,2] [] Required := by
  refine priced 10000 [(140,p 0xca649cc3c72906962882),(541,p 0xca649cc3c72905922082),(141,p 0xaa641cc3c62905922082),(461,p 0x9a641cc3c62904922082),(140,p 0x99e39cc3c62904922082),(80,p 0x99e39cc3c629038a1082),(140,p 0x99e39cc34629038a1082)] ?_
  decide +kernel

theorem step18255 : Forces 13 101 8 [1,0,0,6,0,4,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step40410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40411⟩, step40412⟩, True.intro⟩, step40413⟩, True.intro⟩, step40414⟩, step40415⟩, True.intro⟩, step40416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8435 : Forces 13 101 7 [1,0,0,6,0,4,0,0,3,0,5,2] [] Required := by
  refine advance 10 12 ?_ step18255
  decide +kernel

theorem step40417 : Forces 13 101 9 [1,0,0,0,6,4,0,0,3,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step223395 : Forces 13 101 12 [1,8,0,0,6,4,0,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step316857 : Forces 13 101 13 [1,8,11,0,6,4,0,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step316858 : Forces 13 101 13 [1,8,11,12,6,4,0,0,3,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step386368 : Forces 13 101 14 [1,8,11,0,6,4,12,0,3,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386369 : Forces 13 101 14 [1,8,11,13,6,4,12,0,3,0,5,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step386370 : Forces 13 101 14 [1,8,11,0,6,4,12,13,3,0,5,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step386371 : Forces 13 101 14 [1,8,11,0,6,4,12,0,3,13,5,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step316859 : Forces 13 101 13 [1,8,11,0,6,4,12,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step386368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386370⟩, True.intro⟩, step386371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386372 : Forces 13 101 14 [1,8,11,0,6,4,0,12,3,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step386373 : Forces 13 101 14 [1,8,11,13,6,4,0,12,3,0,5,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step423427 : Forces 13 101 15 [1,8,11,0,6,4,13,12,3,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423428 : Forces 13 101 15 [1,8,11,14,6,4,13,12,3,0,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step423429 : Forces 13 101 15 [1,8,11,0,6,4,13,12,3,14,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step386374 : Forces 13 101 14 [1,8,11,0,6,4,13,12,3,0,5,2] [] Required := by
  refine splitGap ?_ step423427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386375 : Forces 13 101 14 [1,8,11,0,6,4,0,12,3,13,5,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step316860 : Forces 13 101 13 [1,8,11,0,6,4,0,12,3,0,5,2] [] Required := by
  refine splitGap ?_ step386372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386373⟩, True.intro⟩, True.intro⟩, step386374⟩, True.intro⟩, True.intro⟩, step386375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316861 : Forces 13 101 13 [1,8,11,0,6,4,0,0,3,12,5,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step223396 : Forces 13 101 12 [1,8,11,0,6,4,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step316857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316858⟩, True.intro⟩, True.intro⟩, step316859⟩, step316860⟩, True.intro⟩, step316861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316862 : Forces 13 101 13 [1,8,0,11,6,4,0,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step316863 : Forces 13 101 13 [1,8,12,11,6,4,0,0,3,0,5,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step386376 : Forces 13 101 14 [1,8,0,11,6,4,12,0,3,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386377 : Forces 13 101 14 [1,8,13,11,6,4,12,0,3,0,5,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step386378 : Forces 13 101 14 [1,8,0,11,6,4,12,13,3,0,5,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step386379 : Forces 13 101 14 [1,8,0,11,6,4,12,0,3,13,5,2] [] Required := by
  refine collision 3 6 8 11 21 ?_
  decide +kernel

theorem step316864 : Forces 13 101 13 [1,8,0,11,6,4,12,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step386376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386378⟩, True.intro⟩, step386379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316865 : Forces 13 101 13 [1,8,0,11,6,4,0,12,3,0,5,2] [] Required := by
  refine priced 10000 [(179,p 0xc98a48c520a92730939439c834618830c2),(535,p 0xc98a48c520a92730939439c834518828c2),(179,p 0xc98a48c520992730939439c834518828c2),(178,p 0x32629229481e39cc24318818c2)] ?_
  decide +kernel

theorem step316866 : Forces 13 101 13 [1,8,0,11,6,4,0,0,3,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step223397 : Forces 13 101 12 [1,8,0,11,6,4,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step316862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316864⟩, step316865⟩, True.intro⟩, step316866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316867 : Forces 13 101 13 [1,8,0,0,6,4,11,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step316868 : Forces 13 101 13 [1,8,12,0,6,4,11,0,3,0,5,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step386380 : Forces 13 101 14 [1,8,0,12,6,4,11,0,3,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386381 : Forces 13 101 14 [1,8,13,12,6,4,11,0,3,0,5,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step386382 : Forces 13 101 14 [1,8,0,12,6,4,11,13,3,0,5,2] [] Required := by
  refine priced 10000 [(278,p 0x64c524629034618830c2),(833,p 0x64c524629034418820c2)] ?_
  decide +kernel

theorem step386383 : Forces 13 101 14 [1,8,0,12,6,4,11,0,3,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step316869 : Forces 13 101 13 [1,8,0,12,6,4,11,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step386380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386382⟩, True.intro⟩, step386383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316870 : Forces 13 101 13 [1,8,0,0,6,4,11,12,3,0,5,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step316871 : Forces 13 101 13 [1,8,0,0,6,4,11,0,3,12,5,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step223398 : Forces 13 101 12 [1,8,0,0,6,4,11,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step316867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316868⟩, step316869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316870⟩, True.intro⟩, step316871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316872 : Forces 13 101 13 [1,8,0,0,6,4,0,11,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step386384 : Forces 13 101 14 [1,8,12,0,6,4,0,11,3,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step386385 : Forces 13 101 14 [1,8,12,13,6,4,0,11,3,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step386386 : Forces 13 101 14 [1,8,12,0,6,4,13,11,3,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52078c41842082102)] ?_
  decide +kernel

theorem step386387 : Forces 13 101 14 [1,8,12,0,6,4,0,11,3,13,5,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step316873 : Forces 13 101 13 [1,8,12,0,6,4,0,11,3,0,5,2] [] Required := by
  refine splitGap ?_ step386384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386385⟩, True.intro⟩, True.intro⟩, step386386⟩, True.intro⟩, True.intro⟩, step386387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316874 : Forces 13 101 13 [1,8,0,12,6,4,0,11,3,0,5,2] [] Required := by
  refine priced 10000 [(179,p 0xc98a48c520a92730939439c834618830c2),(535,p 0xc98a48c520a92730939439c834518828c2),(179,p 0xc98a48c520992730939439c834518828c2),(178,p 0x32629229481e39cc24318818c2)] ?_
  decide +kernel

theorem step316875 : Forces 13 101 13 [1,8,0,0,6,4,12,11,3,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0x326292314814a38f34518828c2),(172,p 0x19314918a40d2c418820c2)] ?_
  decide +kernel

theorem step316876 : Forces 13 101 13 [1,8,0,0,6,4,0,11,3,12,5,2] [] Required := by
  refine priced 10000 [(417,p 0x1324e610728d2c318818c2),(1250,p 0x111ce60e728d2c318818c2),(416,p 0x111ce60e728d24318818c2)] ?_
  decide +kernel

theorem step223399 : Forces 13 101 12 [1,8,0,0,6,4,0,11,3,0,5,2] [] Required := by
  refine splitGap ?_ step316872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316873⟩, step316874⟩, True.intro⟩, True.intro⟩, step316875⟩, True.intro⟩, True.intro⟩, step316876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223400 : Forces 13 101 12 [1,8,0,0,6,4,0,0,3,11,5,2] [] Required := by
  refine priced 3 [(1,p 0x54f1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step144885 : Forces 13 101 11 [1,8,0,0,6,4,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223396⟩, step223397⟩, True.intro⟩, True.intro⟩, step223398⟩, step223399⟩, True.intro⟩, step223400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83918 : Forces 13 101 10 [1,8,0,0,6,4,0,0,3,0,5,2] [] Required := by
  refine advance 4 6 ?_ step144885
  decide +kernel

theorem step40418 : Forces 13 101 9 [1,8,0,0,6,4,0,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step83918
  decide +kernel

theorem step83919 : Forces 13 101 10 [1,0,8,0,6,4,0,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step83920 : Forces 13 101 10 [1,9,8,0,6,4,0,0,3,0,5,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step83921 : Forces 13 101 10 [1,0,8,9,6,4,0,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step223401 : Forces 13 101 12 [1,0,8,0,6,4,9,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step223402 : Forces 13 101 12 [1,11,8,0,6,4,9,0,3,0,5,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step223403 : Forces 13 101 12 [1,0,8,11,6,4,9,0,3,0,5,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step223404 : Forces 13 101 12 [1,0,8,0,6,4,9,11,3,0,5,2] [] Required := by
  refine priced 10002 [(441,p 0x19314918a40f18831a2082),(147,p 0x19314918a40d1083122082),(687,p 0xc98a48d1083122082),(49,p 0x32629218840e1882),(147,p 0x1529490e1882)] ?_
  decide +kernel

theorem step223405 : Forces 13 101 12 [1,0,8,0,6,4,9,0,3,11,5,2] [] Required := by
  refine collision 4 7 8 11 19 ?_
  decide +kernel

theorem step144886 : Forces 13 101 11 [1,0,8,0,6,4,9,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step223402⟩, True.intro⟩, step223403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223404⟩, True.intro⟩, step223405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83922 : Forces 13 101 10 [1,0,8,0,6,4,9,0,3,0,5,2] [] Required := by
  refine advance 4 6 ?_ step144886
  decide +kernel

theorem step83923 : Forces 13 101 10 [1,0,8,0,6,4,0,9,3,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0x19314918a41524e612728d1883162882),(727,p 0x19314918a41324e612728d1883162882),(182,p 0x19314918a41324e612728d14830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step83924 : Forces 13 101 10 [1,0,8,0,6,4,0,0,3,9,5,2] [] Required := by
  refine priced 10000 [(714,p 0x5d324e60e728f1883122082),(238,p 0x4d11ce60e728d14830e1882),(953,p 0x9a239cc14840e1882),(238,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step40419 : Forces 13 101 9 [1,0,8,0,6,4,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step83919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83920⟩, True.intro⟩, step83921⟩, True.intro⟩, True.intro⟩, step83922⟩, step83923⟩, True.intro⟩, step83924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40420 : Forces 13 101 9 [1,0,0,8,6,4,0,0,3,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0x32629265928e612728939079a3082),(541,p 0x32629265324e60e72873906962882),(270,p 0x1931492678e730739448e1882),(270,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step40421 : Forces 13 101 9 [1,0,0,0,6,4,8,0,3,0,5,2] [] Required := by
  refine priced 9998 [(357,p 0x32629264c41c620c29052679e3882),(357,p 0x193149264a0e21061e58e1882),(357,p 0xc98a49321071a48e1882),(1429,p 0x38a1082)] ?_
  decide +kernel

theorem step40422 : Forces 13 101 9 [1,0,0,0,6,4,0,8,3,0,5,2] [] Required := by
  refine priced 9999 [(622,p 0x32629231482649cc24e51e6962882),(400,p 0x32629231482649cc24e51a5922082),(89,p 0x64c524629020e71a48e1882),(622,p 0x38a1082)] ?_
  decide +kernel

theorem step40423 : Forces 13 101 9 [1,0,0,0,6,4,0,0,3,8,5,2] [] Required := by
  refine priced 80 [(1,p 0xcaa49cc20e51e7962882),(4,p 0xca649cc20e51e5962882),(2,p 0x9a239cc1ce51a58e1882),(7,p 0x4d11ce61638e1882),(2,p 0x44f1ce61638a1082)] ?_
  decide +kernel

theorem step18256 : Forces 13 101 8 [1,0,0,0,6,4,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step40417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40418⟩, step40419⟩, step40420⟩, True.intro⟩, True.intro⟩, step40421⟩, step40422⟩, True.intro⟩, step40423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8436 : Forces 13 101 7 [1,0,0,0,6,4,0,0,3,0,5,2] [] Required := by
  refine advance 10 12 ?_ step18256
  decide +kernel

end Pure13L101
