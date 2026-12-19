import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step65894 : Forces 13 101 10 [1,7,6,0,0,0,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a278a41852082902),(1,p 0x6594c941c89e68841842082102),(1,p 0x6534c841c79a2908)] ?_
  decide +kernel

theorem step65895 : Forces 13 101 10 [1,7,6,9,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step121046 : Forces 13 101 11 [1,7,6,0,9,0,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step121047 : Forces 13 101 11 [1,7,6,10,9,0,4,0,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step121048 : Forces 13 101 11 [1,7,6,0,9,10,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step121049 : Forces 13 101 11 [1,7,6,0,9,0,4,10,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step193043 : Forces 13 101 12 [1,7,6,0,9,0,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step193044 : Forces 13 101 12 [1,7,6,11,9,0,4,0,10,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step281403 : Forces 13 101 13 [1,7,6,0,9,11,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step281404 : Forces 13 101 13 [1,7,6,12,9,11,4,0,10,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step449556 : Forces 13 101 18 [1,7,6,0,9,11,4,12,10,0,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449557 : Forces 13 101 18 [1,7,6,17,9,11,4,12,10,0,2,3] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step449558 : Forces 13 101 18 [1,7,6,0,9,11,4,12,10,17,2,3] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step445707 : Forces 13 101 17 [1,7,6,0,9,11,4,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step449556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435720 : Forces 13 101 16 [1,7,6,0,9,11,4,12,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step445707
  decide +kernel

theorem step411925 : Forces 13 101 15 [1,7,6,0,9,11,4,12,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step435720
  decide +kernel

theorem step364580 : Forces 13 101 14 [1,7,6,0,9,11,4,12,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step411925
  decide +kernel

theorem step281405 : Forces 13 101 13 [1,7,6,0,9,11,4,12,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step364580
  decide +kernel

theorem step281406 : Forces 13 101 13 [1,7,6,0,9,11,4,0,10,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step193045 : Forces 13 101 12 [1,7,6,0,9,11,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step281403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281405⟩, True.intro⟩, step281406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281407 : Forces 13 101 13 [1,7,6,0,9,0,4,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step281408 : Forces 13 101 13 [1,7,6,12,9,0,4,11,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step281409 : Forces 13 101 13 [1,7,6,0,9,12,4,11,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step281410 : Forces 13 101 13 [1,7,6,0,9,0,4,11,10,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step193046 : Forces 13 101 12 [1,7,6,0,9,0,4,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step281407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281408⟩, True.intro⟩, step281409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193047 : Forces 13 101 12 [1,7,6,0,9,0,4,0,10,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step121050 : Forces 13 101 11 [1,7,6,0,9,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step193043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193044⟩, True.intro⟩, step193045⟩, True.intro⟩, step193046⟩, True.intro⟩, step193047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121051 : Forces 13 101 11 [1,7,6,0,9,0,4,0,0,10,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x32890838f1cc5162106),(3333,p 0x2689083863182108),(1667,p 0x2108)] ?_
  decide +kernel

theorem step65896 : Forces 13 101 10 [1,7,6,0,9,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step121046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121047⟩, True.intro⟩, step121048⟩, True.intro⟩, step121049⟩, step121050⟩, step121051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65897 : Forces 13 101 10 [1,7,6,0,0,9,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step65898 : Forces 13 101 10 [1,7,6,0,0,0,4,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step121052 : Forces 13 101 11 [1,7,6,0,0,0,4,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step121053 : Forces 13 101 11 [1,7,6,10,0,0,4,0,9,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step193048 : Forces 13 101 12 [1,7,6,0,10,0,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step193049 : Forces 13 101 12 [1,7,6,11,10,0,4,0,9,0,2,3] [] Required := by
  refine priced 5 [(1,p 0xc96a493250722398a)] ?_
  decide +kernel

theorem step281411 : Forces 13 101 13 [1,7,6,0,10,11,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step281412 : Forces 13 101 13 [1,7,6,12,10,11,4,0,9,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step281413 : Forces 13 101 13 [1,7,6,0,10,11,4,12,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step281414 : Forces 13 101 13 [1,7,6,0,10,11,4,0,9,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step193050 : Forces 13 101 12 [1,7,6,0,10,11,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281413⟩, True.intro⟩, step281414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281415 : Forces 13 101 13 [1,7,6,0,10,0,4,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step445708 : Forces 13 101 17 [1,7,6,12,10,0,4,11,9,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step445709 : Forces 13 101 17 [1,7,6,12,10,16,4,11,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step445710 : Forces 13 101 17 [1,7,6,12,10,0,4,11,9,16,2,3] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step435721 : Forces 13 101 16 [1,7,6,12,10,0,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step445708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411926 : Forces 13 101 15 [1,7,6,12,10,0,4,11,9,0,2,3] [] Required := by
  refine advance 6 8 ?_ step435721
  decide +kernel

theorem step364581 : Forces 13 101 14 [1,7,6,12,10,0,4,11,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step411926
  decide +kernel

theorem step281416 : Forces 13 101 13 [1,7,6,12,10,0,4,11,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step364581
  decide +kernel

theorem step449559 : Forces 13 101 18 [1,7,6,0,10,12,4,11,9,0,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449560 : Forces 13 101 18 [1,7,6,17,10,12,4,11,9,0,2,3] [] Required := by
  refine collision 3 5 5 8 27 ?_
  decide +kernel

theorem step449561 : Forces 13 101 18 [1,7,6,0,10,12,4,11,9,17,2,3] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step445711 : Forces 13 101 17 [1,7,6,0,10,12,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step449559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435722 : Forces 13 101 16 [1,7,6,0,10,12,4,11,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step445711
  decide +kernel

theorem step411927 : Forces 13 101 15 [1,7,6,0,10,12,4,11,9,0,2,3] [] Required := by
  refine advance 6 8 ?_ step435722
  decide +kernel

theorem step364582 : Forces 13 101 14 [1,7,6,0,10,12,4,11,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step411927
  decide +kernel

theorem step281417 : Forces 13 101 13 [1,7,6,0,10,12,4,11,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step364582
  decide +kernel

theorem step281418 : Forces 13 101 13 [1,7,6,0,10,0,4,11,9,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step193051 : Forces 13 101 12 [1,7,6,0,10,0,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step281415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281416⟩, True.intro⟩, step281417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193052 : Forces 13 101 12 [1,7,6,0,10,0,4,0,9,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step121054 : Forces 13 101 11 [1,7,6,0,10,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step193048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193049⟩, True.intro⟩, step193050⟩, True.intro⟩, step193051⟩, True.intro⟩, step193052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121055 : Forces 13 101 11 [1,7,6,0,0,10,4,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step121056 : Forces 13 101 11 [1,7,6,0,0,0,4,10,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step121057 : Forces 13 101 11 [1,7,6,0,0,0,4,0,9,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c89e58a41842082102),(1,p 0x132507227962906)] ?_
  decide +kernel

theorem step65899 : Forces 13 101 10 [1,7,6,0,0,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step121052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121053⟩, step121054⟩, step121055⟩, True.intro⟩, step121056⟩, True.intro⟩, step121057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65900 : Forces 13 101 10 [1,7,6,0,0,0,4,0,0,9,2,3] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step31109 : Forces 13 101 9 [1,7,6,0,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65895⟩, step65896⟩, step65897⟩, True.intro⟩, step65898⟩, step65899⟩, step65900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14162 : Forces 13 101 8 [1,7,6,0,0,0,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step31109
  decide +kernel

theorem step31110 : Forces 13 101 9 [1,0,6,7,0,0,4,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a2394814a3162882),(1,p 0x32ca64a0e44f18a4122082),(1,p 0x329a6420e3cd14a40e1882)] ?_
  decide +kernel

theorem step31111 : Forces 13 101 9 [1,8,6,7,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step31112 : Forces 13 101 9 [1,0,6,7,8,0,4,0,0,0,2,3] [] Required := by
  refine priced 10002 [(417,p 0x32cb2620e44831439881cc3162882),(833,p 0x19653250722398a1cc4162882)] ?_
  decide +kernel

theorem step65901 : Forces 13 101 10 [1,0,6,7,0,8,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step65902 : Forces 13 101 10 [1,9,6,7,0,8,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6594c941c420c3c62902946),(715,p 0x32ba64a0e21061e3148),(714,p 0x194d321071a2948),(714,p 0x264210)] ?_
  decide +kernel

theorem step65903 : Forces 13 101 10 [1,0,6,7,9,8,4,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step65904 : Forces 13 101 10 [1,0,6,7,0,8,4,9,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step65905 : Forces 13 101 10 [1,0,6,7,0,8,4,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step65906 : Forces 13 101 10 [1,0,6,7,0,8,4,0,0,9,2,3] [] Required := by
  refine priced 9999 [(217,p 0xcb2520e250622394818a3122082),(218,p 0xcb24a0e25061e394818a3122082),(869,p 0xca6420e21061e314814a3122082),(1087,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step31113 : Forces 13 101 9 [1,0,6,7,0,8,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65902⟩, True.intro⟩, True.intro⟩, step65903⟩, True.intro⟩, True.intro⟩, step65904⟩, step65905⟩, step65906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65907 : Forces 13 101 10 [1,0,6,7,0,0,4,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step65908 : Forces 13 101 10 [1,9,6,7,0,0,4,8,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x32992940949c89a2948),(1666,p 0x194c94a07962948),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step65909 : Forces 13 101 10 [1,0,6,7,9,0,4,8,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0624e4c831441881cc3162882),(625,p 0xcb24a50252722398a18c4162882),(416,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step65910 : Forces 13 101 10 [1,0,6,7,0,9,4,8,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step65911 : Forces 13 101 10 [1,0,6,7,0,0,4,8,9,0,2,3] [] Required := by
  refine priced 10000 [(545,p 0x19314918a40c51c9a241481ca3162882),(182,p 0x64b52489a294814a3122082),(455,p 0x64a52489a294814a3122082),(182,p 0x32529244b14a4122082),(363,p 0x18c60a1082)] ?_
  decide +kernel

theorem step65912 : Forces 13 101 10 [1,0,6,7,0,0,4,8,0,9,2,3] [] Required := by
  refine priced 10001 [(508,p 0xc98940c49c9a241481ca3162882),(429,p 0xc94940949c89a294814a3122082),(391,p 0x4a523cb14a40e1882),(508,p 0xf14a50a1082),(391,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step31114 : Forces 13 101 9 [1,0,6,7,0,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step65907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65908⟩, True.intro⟩, True.intro⟩, step65909⟩, step65910⟩, True.intro⟩, True.intro⟩, step65911⟩, step65912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31115 : Forces 13 101 9 [1,0,6,7,0,0,4,0,8,0,2,3] [] Required := by
  refine priced 10000 [(263,p 0x32629264b41c9a239481ca3162882),(263,p 0x3262924c941c99e314814a3122082),(263,p 0x3262924c941c89e294814a3122082),(790,p 0x325a924c941c89e294814a3122082)] ?_
  decide +kernel

theorem step31116 : Forces 13 101 9 [1,0,6,7,0,0,4,0,0,8,2,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step14163 : Forces 13 101 8 [1,0,6,7,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step31110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31111⟩, True.intro⟩, True.intro⟩, step31112⟩, step31113⟩, True.intro⟩, step31114⟩, step31115⟩, step31116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31117 : Forces 13 101 9 [1,0,6,0,7,0,4,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step121058 : Forces 13 101 11 [1,8,6,0,7,0,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step121059 : Forces 13 101 11 [1,8,6,10,7,0,4,0,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step121060 : Forces 13 101 11 [1,8,6,0,7,10,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step121061 : Forces 13 101 11 [1,8,6,0,7,0,4,10,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step193053 : Forces 13 101 12 [1,8,6,0,7,0,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step193054 : Forces 13 101 12 [1,8,6,11,7,0,4,0,10,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step193055 : Forces 13 101 12 [1,8,6,0,7,11,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step193056 : Forces 13 101 12 [1,8,6,0,7,0,4,11,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step193057 : Forces 13 101 12 [1,8,6,0,7,0,4,0,10,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x990838f18c5162106)] ?_
  decide +kernel

theorem step121062 : Forces 13 101 11 [1,8,6,0,7,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step193053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193054⟩, True.intro⟩, step193055⟩, True.intro⟩, step193056⟩, True.intro⟩, step193057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121063 : Forces 13 101 11 [1,8,6,0,7,0,4,0,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65913 : Forces 13 101 10 [1,8,6,0,7,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step121058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121059⟩, True.intro⟩, step121060⟩, True.intro⟩, step121061⟩, step121062⟩, step121063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31118 : Forces 13 101 9 [1,8,6,0,7,0,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65913
  decide +kernel

theorem step31119 : Forces 13 101 9 [1,0,6,8,7,0,4,0,0,0,2,3] [] Required := by
  refine priced 10002 [(417,p 0x32cb2620e44831439881cc3162882),(833,p 0x19653250722398a1cc4162882)] ?_
  decide +kernel

theorem step65914 : Forces 13 101 10 [1,0,6,0,7,8,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step65915 : Forces 13 101 10 [1,9,6,0,7,8,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step65916 : Forces 13 101 10 [1,0,6,9,7,8,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step65917 : Forces 13 101 10 [1,0,6,0,7,8,4,9,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step121064 : Forces 13 101 11 [1,0,6,0,7,8,4,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step364583 : Forces 13 101 14 [1,10,6,0,7,8,4,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step364584 : Forces 13 101 14 [1,10,6,13,7,8,4,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step364585 : Forces 13 101 14 [1,10,6,0,7,8,4,13,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step364586 : Forces 13 101 14 [1,10,6,0,7,8,4,0,9,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step281419 : Forces 13 101 13 [1,10,6,0,7,8,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step364583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364585⟩, True.intro⟩, step364586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193058 : Forces 13 101 12 [1,10,6,0,7,8,4,0,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281419
  decide +kernel

theorem step121065 : Forces 13 101 11 [1,10,6,0,7,8,4,0,9,0,2,3] [] Required := by
  refine advance 0 2 ?_ step193058
  decide +kernel

theorem step121066 : Forces 13 101 11 [1,0,6,10,7,8,4,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step121067 : Forces 13 101 11 [1,0,6,0,7,8,4,10,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step121068 : Forces 13 101 11 [1,0,6,0,7,8,4,0,9,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step65918 : Forces 13 101 10 [1,0,6,0,7,8,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step121064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121065⟩, True.intro⟩, step121066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121067⟩, True.intro⟩, step121068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65919 : Forces 13 101 10 [1,0,6,0,7,8,4,0,0,9,2,3] [] Required := by
  refine priced 9996 [(136,p 0xcb2620e310612829120831e3882),(637,p 0x653250710830d14830e1882),(227,p 0x653250710830b10830e1882),(636,p 0x5d1210710830b10830e1882),(591,p 0x26890838b10830e1882)] ?_
  decide +kernel

theorem step31120 : Forces 13 101 9 [1,0,6,0,7,8,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65915⟩, True.intro⟩, step65916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65917⟩, step65918⟩, step65919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65920 : Forces 13 101 10 [1,0,6,0,7,0,4,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step193059 : Forces 13 101 12 [1,9,6,0,7,0,4,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step364587 : Forces 13 101 14 [1,9,6,11,7,0,4,8,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step364588 : Forces 13 101 14 [1,9,6,11,7,13,4,8,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step411928 : Forces 13 101 15 [1,9,6,11,7,0,4,8,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step411929 : Forces 13 101 15 [1,9,6,11,7,14,4,8,13,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step411930 : Forces 13 101 15 [1,9,6,11,7,0,4,8,13,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step364589 : Forces 13 101 14 [1,9,6,11,7,0,4,8,13,0,2,3] [] Required := by
  refine splitGap ?_ step411928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364590 : Forces 13 101 14 [1,9,6,11,7,0,4,8,0,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step281420 : Forces 13 101 13 [1,9,6,11,7,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step364587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364588⟩, True.intro⟩, True.intro⟩, step364589⟩, step364590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193060 : Forces 13 101 12 [1,9,6,11,7,0,4,8,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281420
  decide +kernel

theorem step193061 : Forces 13 101 12 [1,9,6,0,7,11,4,8,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step364591 : Forces 13 101 14 [1,9,6,0,7,0,4,8,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step364592 : Forces 13 101 14 [1,9,6,13,7,0,4,8,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step411931 : Forces 13 101 15 [1,9,6,0,7,13,4,8,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411932 : Forces 13 101 15 [1,9,6,14,7,13,4,8,11,0,2,3] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step411933 : Forces 13 101 15 [1,9,6,0,7,13,4,8,11,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step364593 : Forces 13 101 14 [1,9,6,0,7,13,4,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step411931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364594 : Forces 13 101 14 [1,9,6,0,7,0,4,8,11,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step281421 : Forces 13 101 13 [1,9,6,0,7,0,4,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step364591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364592⟩, True.intro⟩, step364593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193062 : Forces 13 101 12 [1,9,6,0,7,0,4,8,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281421
  decide +kernel

theorem step193063 : Forces 13 101 12 [1,9,6,0,7,0,4,8,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121069 : Forces 13 101 11 [1,9,6,0,7,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step193059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193060⟩, True.intro⟩, step193061⟩, True.intro⟩, True.intro⟩, step193062⟩, step193063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65921 : Forces 13 101 10 [1,9,6,0,7,0,4,8,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121069
  decide +kernel

theorem step121070 : Forces 13 101 11 [1,0,6,9,7,0,4,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step121071 : Forces 13 101 11 [1,10,6,9,7,0,4,8,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step121072 : Forces 13 101 11 [1,0,6,9,7,10,4,8,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step121073 : Forces 13 101 11 [1,0,6,9,7,0,4,8,10,0,2,3] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step121074 : Forces 13 101 11 [1,0,6,9,7,0,4,8,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step65922 : Forces 13 101 10 [1,0,6,9,7,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step121070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121072⟩, True.intro⟩, True.intro⟩, step121073⟩, step121074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65923 : Forces 13 101 10 [1,0,6,0,7,9,4,8,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step65924 : Forces 13 101 10 [1,0,6,0,7,0,4,8,9,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step121075 : Forces 13 101 11 [1,0,6,0,7,0,4,8,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step121076 : Forces 13 101 11 [1,10,6,0,7,0,4,8,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step121077 : Forces 13 101 11 [1,0,6,10,7,0,4,8,0,9,2,3] [] Required := by
  refine priced 10002 [(682,p 0x64c4a0624e4c831439881cc3162882),(1136,p 0x4a521cc60e1882),(227,p 0x318c)] ?_
  decide +kernel

theorem step121078 : Forces 13 101 11 [1,0,6,0,7,10,4,8,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step121079 : Forces 13 101 11 [1,0,6,0,7,0,4,8,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step65925 : Forces 13 101 10 [1,0,6,0,7,0,4,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step121075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121076⟩, True.intro⟩, step121077⟩, True.intro⟩, step121078⟩, True.intro⟩, True.intro⟩, step121079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31121 : Forces 13 101 9 [1,0,6,0,7,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step65920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65921⟩, True.intro⟩, step65922⟩, True.intro⟩, step65923⟩, True.intro⟩, True.intro⟩, step65924⟩, step65925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65926 : Forces 13 101 10 [1,0,6,0,7,0,4,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step193064 : Forces 13 101 12 [1,9,6,0,7,0,4,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step193065 : Forces 13 101 12 [1,9,6,11,7,0,4,0,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step193066 : Forces 13 101 12 [1,9,6,0,7,11,4,0,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step193067 : Forces 13 101 12 [1,9,6,0,7,0,4,11,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step193068 : Forces 13 101 12 [1,9,6,0,7,0,4,0,8,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121080 : Forces 13 101 11 [1,9,6,0,7,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step193064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193065⟩, True.intro⟩, step193066⟩, True.intro⟩, step193067⟩, True.intro⟩, step193068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65927 : Forces 13 101 10 [1,9,6,0,7,0,4,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121080
  decide +kernel

theorem step65928 : Forces 13 101 10 [1,0,6,9,7,0,4,0,8,0,2,3] [] Required := by
  refine priced 10001 [(49,p 0x19314932620e4c931441881cc3162882),(370,p 0x19314932620e4c8314398818c3162882),(49,p 0x193149325a0e4c8314398818c3162882),(739,p 0xc98a493250722398a1cc4162882),(172,p 0x21080a1082)] ?_
  decide +kernel

theorem step121081 : Forces 13 101 11 [1,0,6,0,7,9,4,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step121082 : Forces 13 101 11 [1,10,6,0,7,9,4,0,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step121083 : Forces 13 101 11 [1,0,6,10,7,9,4,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step121084 : Forces 13 101 11 [1,0,6,0,7,9,4,10,8,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step121085 : Forces 13 101 11 [1,0,6,0,7,9,4,0,8,10,2,3] [] Required := by
  refine collision 4 7 8 11 20 ?_
  decide +kernel

theorem step65929 : Forces 13 101 10 [1,0,6,0,7,9,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step121081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121082⟩, True.intro⟩, step121083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121084⟩, True.intro⟩, step121085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65930 : Forces 13 101 10 [1,0,6,0,7,0,4,9,8,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step65931 : Forces 13 101 10 [1,0,6,0,7,0,4,0,8,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step31122 : Forces 13 101 9 [1,0,6,0,7,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step65926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65927⟩, True.intro⟩, step65928⟩, True.intro⟩, step65929⟩, True.intro⟩, step65930⟩, True.intro⟩, step65931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65932 : Forces 13 101 10 [1,0,6,0,7,0,4,0,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step65933 : Forces 13 101 10 [1,9,6,0,7,0,4,0,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step65934 : Forces 13 101 10 [1,0,6,9,7,0,4,0,0,8,2,3] [] Required := by
  refine priced 9998 [(256,p 0xcb2620e44831441881cc3162882),(1026,p 0x653250722398a18c4122082),(128,p 0x26890838f18c50e1882),(641,p 0x9a2420e18c60a1082)] ?_
  decide +kernel

theorem step65935 : Forces 13 101 10 [1,0,6,0,7,9,4,0,0,8,2,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step65936 : Forces 13 101 10 [1,0,6,0,7,0,4,9,0,8,2,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step65937 : Forces 13 101 10 [1,0,6,0,7,0,4,0,9,8,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step31123 : Forces 13 101 9 [1,0,6,0,7,0,4,0,0,8,2,3] [] Required := by
  refine splitGap ?_ step65932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65933⟩, True.intro⟩, step65934⟩, True.intro⟩, step65935⟩, True.intro⟩, step65936⟩, step65937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14164 : Forces 13 101 8 [1,0,6,0,7,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step31117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31118⟩, True.intro⟩, step31119⟩, True.intro⟩, step31120⟩, True.intro⟩, step31121⟩, step31122⟩, step31123⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
