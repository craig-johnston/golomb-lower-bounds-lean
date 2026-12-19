import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43413 : Forces 13 101 9 [1,0,7,0,0,6,0,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step153473 : Forces 13 101 11 [1,8,7,0,0,6,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step234921 : Forces 13 101 12 [1,8,7,10,0,6,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step234922 : Forces 13 101 12 [1,8,7,10,11,6,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step234923 : Forces 13 101 12 [1,8,7,10,0,6,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step234924 : Forces 13 101 12 [1,8,7,10,0,6,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step234925 : Forces 13 101 12 [1,8,7,10,0,6,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step153474 : Forces 13 101 11 [1,8,7,10,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234922⟩, True.intro⟩, step234923⟩, step234924⟩, True.intro⟩, step234925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153475 : Forces 13 101 11 [1,8,7,0,10,6,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153476 : Forces 13 101 11 [1,8,7,0,0,6,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step234926 : Forces 13 101 12 [1,8,7,0,0,6,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step330459 : Forces 13 101 13 [1,8,7,11,0,6,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step330460 : Forces 13 101 13 [1,8,7,11,12,6,0,10,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step330461 : Forces 13 101 13 [1,8,7,11,0,6,12,10,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step330462 : Forces 13 101 13 [1,8,7,11,0,6,0,10,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234927 : Forces 13 101 12 [1,8,7,11,0,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330460⟩, True.intro⟩, step330461⟩, True.intro⟩, True.intro⟩, step330462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330463 : Forces 13 101 13 [1,8,7,0,11,6,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step395175 : Forces 13 101 14 [1,8,7,12,11,6,0,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step395176 : Forces 13 101 14 [1,8,7,12,11,6,13,10,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step395177 : Forces 13 101 14 [1,8,7,12,11,6,0,10,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step330464 : Forces 13 101 13 [1,8,7,12,11,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395176⟩, True.intro⟩, True.intro⟩, step395177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395178 : Forces 13 101 14 [1,8,7,0,11,6,12,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step395179 : Forces 13 101 14 [1,8,7,13,11,6,12,10,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step395180 : Forces 13 101 14 [1,8,7,0,11,6,12,10,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step330465 : Forces 13 101 13 [1,8,7,0,11,6,12,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330466 : Forces 13 101 13 [1,8,7,0,11,6,0,10,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234928 : Forces 13 101 12 [1,8,7,0,11,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330464⟩, True.intro⟩, True.intro⟩, step330465⟩, True.intro⟩, True.intro⟩, step330466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330467 : Forces 13 101 13 [1,8,7,0,0,6,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step330468 : Forces 13 101 13 [1,8,7,12,0,6,11,10,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step395181 : Forces 13 101 14 [1,8,7,0,12,6,11,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step395182 : Forces 13 101 14 [1,8,7,13,12,6,11,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step395183 : Forces 13 101 14 [1,8,7,0,12,6,11,10,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step330469 : Forces 13 101 13 [1,8,7,0,12,6,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330470 : Forces 13 101 13 [1,8,7,0,0,6,11,10,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234929 : Forces 13 101 12 [1,8,7,0,0,6,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330468⟩, step330469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234930 : Forces 13 101 12 [1,8,7,0,0,6,0,10,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step153477 : Forces 13 101 11 [1,8,7,0,0,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234927⟩, step234928⟩, True.intro⟩, step234929⟩, True.intro⟩, True.intro⟩, step234930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153478 : Forces 13 101 11 [1,8,7,0,0,6,0,0,4,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step90300 : Forces 13 101 10 [1,8,7,0,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153474⟩, step153475⟩, True.intro⟩, step153476⟩, step153477⟩, True.intro⟩, step153478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43414 : Forces 13 101 9 [1,8,7,0,0,6,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90300
  decide +kernel

theorem step90301 : Forces 13 101 10 [1,0,7,8,0,6,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e622394814a3162882),(1,p 0x19314926990730f18a4122082),(1,p 0x314a2688e730d14a40e1882)] ?_
  decide +kernel

theorem step234931 : Forces 13 101 12 [1,9,7,8,0,6,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step234932 : Forces 13 101 12 [1,9,7,8,11,6,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step234933 : Forces 13 101 12 [1,9,7,8,0,6,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step234934 : Forces 13 101 12 [1,9,7,8,0,6,0,11,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step234935 : Forces 13 101 12 [1,9,7,8,0,6,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153479 : Forces 13 101 11 [1,9,7,8,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234932⟩, True.intro⟩, step234933⟩, step234934⟩, True.intro⟩, step234935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90302 : Forces 13 101 10 [1,9,7,8,0,6,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153479
  decide +kernel

theorem step90303 : Forces 13 101 10 [1,0,7,8,9,6,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step90304 : Forces 13 101 10 [1,0,7,8,0,6,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step153480 : Forces 13 101 11 [1,0,7,8,0,6,0,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step330471 : Forces 13 101 13 [1,10,7,8,0,6,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step330472 : Forces 13 101 13 [1,10,7,8,12,6,0,9,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step330473 : Forces 13 101 13 [1,10,7,8,0,6,12,9,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step330474 : Forces 13 101 13 [1,10,7,8,0,6,0,9,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234936 : Forces 13 101 12 [1,10,7,8,0,6,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330472⟩, True.intro⟩, step330473⟩, True.intro⟩, True.intro⟩, step330474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153481 : Forces 13 101 11 [1,10,7,8,0,6,0,9,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234936
  decide +kernel

theorem step153482 : Forces 13 101 11 [1,0,7,8,10,6,0,9,4,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step153483 : Forces 13 101 11 [1,0,7,8,0,6,10,9,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x32629229481e314818a3122082)] ?_
  decide +kernel

theorem step153484 : Forces 13 101 11 [1,0,7,8,0,6,0,9,4,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step90305 : Forces 13 101 10 [1,0,7,8,0,6,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153481⟩, True.intro⟩, True.intro⟩, step153482⟩, True.intro⟩, step153483⟩, True.intro⟩, True.intro⟩, step153484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90306 : Forces 13 101 10 [1,0,7,8,0,6,0,0,4,9,3,2] [] Required := by
  refine priced 10000 [(417,p 0x65524e61e394818a3122082),(416,p 0x55120e61e314818a3122082),(1250,p 0x2688e730d14a40e1882)] ?_
  decide +kernel

theorem step43415 : Forces 13 101 9 [1,0,7,8,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90302⟩, True.intro⟩, True.intro⟩, step90303⟩, True.intro⟩, step90304⟩, step90305⟩, True.intro⟩, step90306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90307 : Forces 13 101 10 [1,0,7,0,8,6,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step234937 : Forces 13 101 12 [1,9,7,0,8,6,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step234938 : Forces 13 101 12 [1,9,7,11,8,6,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step234939 : Forces 13 101 12 [1,9,7,0,8,6,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step330475 : Forces 13 101 13 [1,9,7,0,8,6,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step330476 : Forces 13 101 13 [1,9,7,12,8,6,0,11,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step395184 : Forces 13 101 14 [1,9,7,0,8,6,12,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step395185 : Forces 13 101 14 [1,9,7,13,8,6,12,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step395186 : Forces 13 101 14 [1,9,7,0,8,6,12,11,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step330477 : Forces 13 101 13 [1,9,7,0,8,6,12,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step395184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330478 : Forces 13 101 13 [1,9,7,0,8,6,0,11,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234940 : Forces 13 101 12 [1,9,7,0,8,6,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330476⟩, True.intro⟩, True.intro⟩, step330477⟩, True.intro⟩, True.intro⟩, step330478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234941 : Forces 13 101 12 [1,9,7,0,8,6,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153485 : Forces 13 101 11 [1,9,7,0,8,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234938⟩, True.intro⟩, True.intro⟩, step234939⟩, step234940⟩, True.intro⟩, step234941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90308 : Forces 13 101 10 [1,9,7,0,8,6,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153485
  decide +kernel

theorem step90309 : Forces 13 101 10 [1,0,7,9,8,6,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0xc98a4994c939841ca1ce4162882),(666,p 0x64c5249a641cc1ce5122082)] ?_
  decide +kernel

theorem step153486 : Forces 13 101 11 [1,0,7,0,8,6,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step330479 : Forces 13 101 13 [1,10,7,0,8,6,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330480 : Forces 13 101 13 [1,10,7,12,8,6,9,0,4,0,3,2] [] Required := by
  refine priced 10002 [(638,p 0x64c524c928389418420a),(426,p 0x64c524a928388418420a),(213,p 0x19314926420e)] ?_
  decide +kernel

theorem step395187 : Forces 13 101 14 [1,10,7,0,8,6,9,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step395188 : Forces 13 101 14 [1,10,7,13,8,6,9,12,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step395189 : Forces 13 101 14 [1,10,7,0,8,6,9,12,4,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step330481 : Forces 13 101 13 [1,10,7,0,8,6,9,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step395187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330482 : Forces 13 101 13 [1,10,7,0,8,6,9,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234942 : Forces 13 101 12 [1,10,7,0,8,6,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330481⟩, True.intro⟩, step330482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153487 : Forces 13 101 11 [1,10,7,0,8,6,9,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234942
  decide +kernel

theorem step153488 : Forces 13 101 11 [1,0,7,10,8,6,9,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step153489 : Forces 13 101 11 [1,0,7,0,8,6,9,10,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step153490 : Forces 13 101 11 [1,0,7,0,8,6,9,0,4,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step90310 : Forces 13 101 10 [1,0,7,0,8,6,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153487⟩, True.intro⟩, step153488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153489⟩, True.intro⟩, step153490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153491 : Forces 13 101 11 [1,0,7,0,8,6,0,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step330483 : Forces 13 101 13 [1,10,7,0,8,6,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step330484 : Forces 13 101 13 [1,10,7,12,8,6,0,9,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step330485 : Forces 13 101 13 [1,10,7,0,8,6,12,9,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step330486 : Forces 13 101 13 [1,10,7,0,8,6,0,9,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234943 : Forces 13 101 12 [1,10,7,0,8,6,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330484⟩, True.intro⟩, True.intro⟩, step330485⟩, True.intro⟩, True.intro⟩, step330486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153492 : Forces 13 101 11 [1,10,7,0,8,6,0,9,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234943
  decide +kernel

theorem step153493 : Forces 13 101 11 [1,0,7,10,8,6,0,9,4,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step153494 : Forces 13 101 11 [1,0,7,0,8,6,10,9,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f1883162882),(527,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step153495 : Forces 13 101 11 [1,0,7,0,8,6,0,9,4,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step90311 : Forces 13 101 10 [1,0,7,0,8,6,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153492⟩, True.intro⟩, step153493⟩, True.intro⟩, True.intro⟩, step153494⟩, True.intro⟩, True.intro⟩, step153495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90312 : Forces 13 101 10 [1,0,7,0,8,6,0,0,4,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step43416 : Forces 13 101 9 [1,0,7,0,8,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90308⟩, True.intro⟩, step90309⟩, True.intro⟩, True.intro⟩, step90310⟩, step90311⟩, True.intro⟩, step90312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90313 : Forces 13 101 10 [1,0,7,0,0,6,8,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step234944 : Forces 13 101 12 [1,9,7,0,0,6,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step330487 : Forces 13 101 13 [1,9,7,11,0,6,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step330488 : Forces 13 101 13 [1,9,7,11,12,6,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step330489 : Forces 13 101 13 [1,9,7,11,0,6,8,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step330490 : Forces 13 101 13 [1,9,7,11,0,6,8,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234945 : Forces 13 101 12 [1,9,7,11,0,6,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330488⟩, True.intro⟩, True.intro⟩, step330489⟩, True.intro⟩, step330490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234946 : Forces 13 101 12 [1,9,7,0,11,6,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step330491 : Forces 13 101 13 [1,9,7,0,0,6,8,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step330492 : Forces 13 101 13 [1,9,7,12,0,6,8,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step395190 : Forces 13 101 14 [1,9,7,0,12,6,8,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step395191 : Forces 13 101 14 [1,9,7,13,12,6,8,11,4,0,3,2] [] Required := by
  refine collision 1 4 5 9 29 ?_
  decide +kernel

theorem step395192 : Forces 13 101 14 [1,9,7,0,12,6,8,11,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step330493 : Forces 13 101 13 [1,9,7,0,12,6,8,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step395190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330494 : Forces 13 101 13 [1,9,7,0,0,6,8,11,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234947 : Forces 13 101 12 [1,9,7,0,0,6,8,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330492⟩, step330493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234948 : Forces 13 101 12 [1,9,7,0,0,6,8,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153496 : Forces 13 101 11 [1,9,7,0,0,6,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234945⟩, step234946⟩, True.intro⟩, True.intro⟩, step234947⟩, True.intro⟩, step234948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90314 : Forces 13 101 10 [1,9,7,0,0,6,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153496
  decide +kernel

theorem step90315 : Forces 13 101 10 [1,0,7,9,0,6,8,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step153497 : Forces 13 101 11 [1,0,7,0,9,6,8,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step330495 : Forces 13 101 13 [1,10,7,0,9,6,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330496 : Forces 13 101 13 [1,10,7,12,9,6,8,0,4,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step395193 : Forces 13 101 14 [1,10,7,0,9,6,8,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step395194 : Forces 13 101 14 [1,10,7,13,9,6,8,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step395195 : Forces 13 101 14 [1,10,7,0,9,6,8,12,4,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step330497 : Forces 13 101 13 [1,10,7,0,9,6,8,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step395193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330498 : Forces 13 101 13 [1,10,7,0,9,6,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234949 : Forces 13 101 12 [1,10,7,0,9,6,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330497⟩, True.intro⟩, step330498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153498 : Forces 13 101 11 [1,10,7,0,9,6,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234949
  decide +kernel

theorem step153499 : Forces 13 101 11 [1,0,7,10,9,6,8,0,4,0,3,2] [] Required := by
  refine priced 10002 [(441,p 0x32629264941c4a0c25051a2082),(147,p 0x193149324a0e2506122082),(687,p 0x193149264a0e2106122082),(49,p 0x32629225080e1882),(147,p 0x2a529225080e1882)] ?_
  decide +kernel

theorem step153500 : Forces 13 101 11 [1,0,7,0,9,6,8,10,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step153501 : Forces 13 101 11 [1,0,7,0,9,6,8,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90316 : Forces 13 101 10 [1,0,7,0,9,6,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153498⟩, True.intro⟩, step153499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153500⟩, True.intro⟩, step153501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153502 : Forces 13 101 11 [1,0,7,0,0,6,8,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step153503 : Forces 13 101 11 [1,10,7,0,0,6,8,9,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step153504 : Forces 13 101 11 [1,0,7,10,0,6,8,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step153505 : Forces 13 101 11 [1,0,7,0,10,6,8,9,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f1883162882),(527,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step153506 : Forces 13 101 11 [1,0,7,0,0,6,8,9,4,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step90317 : Forces 13 101 10 [1,0,7,0,0,6,8,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153503⟩, True.intro⟩, step153504⟩, step153505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90318 : Forces 13 101 10 [1,0,7,0,0,6,8,0,4,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step43417 : Forces 13 101 9 [1,0,7,0,0,6,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90314⟩, True.intro⟩, step90315⟩, step90316⟩, True.intro⟩, True.intro⟩, step90317⟩, True.intro⟩, step90318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90319 : Forces 13 101 10 [1,0,7,0,0,6,0,8,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step234950 : Forces 13 101 12 [1,9,7,0,0,6,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step395196 : Forces 13 101 14 [1,9,7,11,0,6,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428718 : Forces 13 101 15 [1,9,7,11,13,6,0,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428719 : Forces 13 101 15 [1,9,7,11,13,6,14,8,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step428720 : Forces 13 101 15 [1,9,7,11,13,6,0,8,4,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step395197 : Forces 13 101 14 [1,9,7,11,13,6,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428719⟩, True.intro⟩, True.intro⟩, step428720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395198 : Forces 13 101 14 [1,9,7,11,0,6,13,8,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step395199 : Forces 13 101 14 [1,9,7,11,0,6,0,8,4,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step330499 : Forces 13 101 13 [1,9,7,11,0,6,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step395196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395197⟩, True.intro⟩, step395198⟩, True.intro⟩, True.intro⟩, step395199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234951 : Forces 13 101 12 [1,9,7,11,0,6,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step330499
  decide +kernel

theorem step234952 : Forces 13 101 12 [1,9,7,0,11,6,0,8,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step234953 : Forces 13 101 12 [1,9,7,0,0,6,11,8,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step234954 : Forces 13 101 12 [1,9,7,0,0,6,0,8,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153507 : Forces 13 101 11 [1,9,7,0,0,6,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234951⟩, step234952⟩, True.intro⟩, step234953⟩, True.intro⟩, True.intro⟩, step234954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90320 : Forces 13 101 10 [1,9,7,0,0,6,0,8,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153507
  decide +kernel

theorem step153508 : Forces 13 101 11 [1,0,7,9,0,6,0,8,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step395200 : Forces 13 101 14 [1,10,7,9,0,6,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step395201 : Forces 13 101 14 [1,10,7,9,13,6,0,8,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step395202 : Forces 13 101 14 [1,10,7,9,0,6,13,8,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step395203 : Forces 13 101 14 [1,10,7,9,0,6,0,8,4,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step330500 : Forces 13 101 13 [1,10,7,9,0,6,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step395200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395201⟩, True.intro⟩, step395202⟩, True.intro⟩, True.intro⟩, step395203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234955 : Forces 13 101 12 [1,10,7,9,0,6,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step330500
  decide +kernel

theorem step153509 : Forces 13 101 11 [1,10,7,9,0,6,0,8,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234955
  decide +kernel

theorem step153510 : Forces 13 101 11 [1,0,7,9,10,6,0,8,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step153511 : Forces 13 101 11 [1,0,7,9,0,6,10,8,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step153512 : Forces 13 101 11 [1,0,7,9,0,6,0,8,4,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step90321 : Forces 13 101 10 [1,0,7,9,0,6,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step153508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153509⟩, True.intro⟩, True.intro⟩, step153510⟩, True.intro⟩, step153511⟩, True.intro⟩, True.intro⟩, step153512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153513 : Forces 13 101 11 [1,0,7,0,9,6,0,8,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step395204 : Forces 13 101 14 [1,10,7,0,9,6,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step395205 : Forces 13 101 14 [1,10,7,13,9,6,0,8,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step428721 : Forces 13 101 15 [1,10,7,0,9,6,13,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428722 : Forces 13 101 15 [1,10,7,14,9,6,13,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step428723 : Forces 13 101 15 [1,10,7,0,9,6,13,8,4,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step395206 : Forces 13 101 14 [1,10,7,0,9,6,13,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395207 : Forces 13 101 14 [1,10,7,0,9,6,0,8,4,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step330501 : Forces 13 101 13 [1,10,7,0,9,6,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step395204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395205⟩, True.intro⟩, True.intro⟩, step395206⟩, True.intro⟩, True.intro⟩, step395207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234956 : Forces 13 101 12 [1,10,7,0,9,6,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step330501
  decide +kernel

theorem step153514 : Forces 13 101 11 [1,10,7,0,9,6,0,8,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234956
  decide +kernel

theorem step153515 : Forces 13 101 11 [1,0,7,10,9,6,0,8,4,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step153516 : Forces 13 101 11 [1,0,7,0,9,6,10,8,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f1883162882),(527,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step153517 : Forces 13 101 11 [1,0,7,0,9,6,0,8,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90322 : Forces 13 101 10 [1,0,7,0,9,6,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step153513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153514⟩, True.intro⟩, step153515⟩, True.intro⟩, True.intro⟩, step153516⟩, True.intro⟩, True.intro⟩, step153517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153518 : Forces 13 101 11 [1,0,7,0,0,6,9,8,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step153519 : Forces 13 101 11 [1,10,7,0,0,6,9,8,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step153520 : Forces 13 101 11 [1,0,7,10,0,6,9,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step153521 : Forces 13 101 11 [1,0,7,0,10,6,9,8,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f1883162882),(527,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step153522 : Forces 13 101 11 [1,0,7,0,0,6,9,8,4,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step90323 : Forces 13 101 10 [1,0,7,0,0,6,9,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step153518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153519⟩, True.intro⟩, step153520⟩, step153521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90324 : Forces 13 101 10 [1,0,7,0,0,6,0,8,4,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43418 : Forces 13 101 9 [1,0,7,0,0,6,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step90319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90320⟩, True.intro⟩, step90321⟩, step90322⟩, True.intro⟩, step90323⟩, True.intro⟩, True.intro⟩, step90324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43419 : Forces 13 101 9 [1,0,7,0,0,6,0,0,4,8,3,2] [] Required := by
  refine priced 10001 [(345,p 0xcaa49cc44f1c83122082),(172,p 0xaa641cc3cd1483122082),(173,p 0xaa241cc3cd10830e1882),(1207,p 0xa9e39cc34b10830e1882),(344,p 0x99e39cc34b10830e1882)] ?_
  decide +kernel

theorem step19385 : Forces 13 101 8 [1,0,7,0,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43414⟩, True.intro⟩, step43415⟩, step43416⟩, True.intro⟩, step43417⟩, step43418⟩, True.intro⟩, step43419⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
