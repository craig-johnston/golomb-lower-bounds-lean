import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step86559 : Forces 13 101 10 [1,7,4,0,0,0,6,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a278a41852082902),(1,p 0x6594c941c89e68841842082102),(1,p 0x6534c841c79a2908)] ?_
  decide +kernel

theorem step86560 : Forces 13 101 10 [1,7,4,9,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step147971 : Forces 13 101 11 [1,7,4,0,9,0,6,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step147972 : Forces 13 101 11 [1,7,4,10,9,0,6,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step147973 : Forces 13 101 11 [1,7,4,0,9,10,6,0,0,0,3,2] [] Required := by
  refine priced 2 [(1,p 0x174d12107122106),(1,p 0x4a52)] ?_
  decide +kernel

theorem step147974 : Forces 13 101 11 [1,7,4,0,9,0,6,10,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step387706 : Forces 13 101 14 [1,7,4,0,9,0,6,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step387707 : Forces 13 101 14 [1,7,4,13,9,0,6,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step424559 : Forces 13 101 15 [1,7,4,0,9,13,6,0,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step424560 : Forces 13 101 15 [1,7,4,14,9,13,6,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e)] ?_
  decide +kernel

theorem step441536 : Forces 13 101 16 [1,7,4,0,9,13,6,14,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441537 : Forces 13 101 16 [1,7,4,15,9,13,6,14,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step441538 : Forces 13 101 16 [1,7,4,0,9,13,6,14,10,15,3,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step424561 : Forces 13 101 15 [1,7,4,0,9,13,6,14,10,0,3,2] [] Required := by
  refine splitGap ?_ step441536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424562 : Forces 13 101 15 [1,7,4,0,9,13,6,0,10,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step387708 : Forces 13 101 14 [1,7,4,0,9,13,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step424559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424561⟩, True.intro⟩, step424562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424563 : Forces 13 101 15 [1,7,4,0,9,0,6,13,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424564 : Forces 13 101 15 [1,7,4,14,9,0,6,13,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step424565 : Forces 13 101 15 [1,7,4,0,9,14,6,13,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step424566 : Forces 13 101 15 [1,7,4,0,9,0,6,13,10,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step387709 : Forces 13 101 14 [1,7,4,0,9,0,6,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step424563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424564⟩, True.intro⟩, step424565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387710 : Forces 13 101 14 [1,7,4,0,9,0,6,0,10,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x1084063182108)] ?_
  decide +kernel

theorem step318830 : Forces 13 101 13 [1,7,4,0,9,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step387706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387707⟩, True.intro⟩, step387708⟩, True.intro⟩, step387709⟩, True.intro⟩, step387710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225836 : Forces 13 101 12 [1,7,4,0,9,0,6,0,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step318830
  decide +kernel

theorem step147975 : Forces 13 101 11 [1,7,4,0,9,0,6,0,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step225836
  decide +kernel

theorem step147976 : Forces 13 101 11 [1,7,4,0,9,0,6,0,0,10,3,2] [] Required := by
  refine priced 8 [(1,p 0xca64a0e3c631458a41842082102),(2,p 0x2689083863182108)] ?_
  decide +kernel

theorem step86561 : Forces 13 101 10 [1,7,4,0,9,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step147971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147972⟩, True.intro⟩, step147973⟩, True.intro⟩, step147974⟩, step147975⟩, step147976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86562 : Forces 13 101 10 [1,7,4,0,0,9,6,0,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5532108162108)] ?_
  decide +kernel

theorem step86563 : Forces 13 101 10 [1,7,4,0,0,0,6,9,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5494a46962108)] ?_
  decide +kernel

theorem step147977 : Forces 13 101 11 [1,7,4,0,0,0,6,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step147978 : Forces 13 101 11 [1,7,4,10,0,0,6,0,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step387711 : Forces 13 101 14 [1,7,4,0,10,0,6,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step387712 : Forces 13 101 14 [1,7,4,13,10,0,6,0,9,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xc98a49325071e398a),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step424567 : Forces 13 101 15 [1,7,4,0,10,13,6,0,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step424568 : Forces 13 101 15 [1,7,4,14,10,13,6,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e)] ?_
  decide +kernel

theorem step424569 : Forces 13 101 15 [1,7,4,0,10,13,6,14,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step424570 : Forces 13 101 15 [1,7,4,0,10,13,6,0,9,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step387713 : Forces 13 101 14 [1,7,4,0,10,13,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step424567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424569⟩, True.intro⟩, step424570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424571 : Forces 13 101 15 [1,7,4,0,10,0,6,13,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424572 : Forces 13 101 15 [1,7,4,14,10,0,6,13,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step441539 : Forces 13 101 16 [1,7,4,0,10,14,6,13,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441540 : Forces 13 101 16 [1,7,4,15,10,14,6,13,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step441541 : Forces 13 101 16 [1,7,4,0,10,14,6,13,9,15,3,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step424573 : Forces 13 101 15 [1,7,4,0,10,14,6,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step441539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424574 : Forces 13 101 15 [1,7,4,0,10,0,6,13,9,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step387714 : Forces 13 101 14 [1,7,4,0,10,0,6,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step424571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424572⟩, True.intro⟩, step424573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387715 : Forces 13 101 14 [1,7,4,0,10,0,6,0,9,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x1084063182108)] ?_
  decide +kernel

theorem step318831 : Forces 13 101 13 [1,7,4,0,10,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step387711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387712⟩, True.intro⟩, step387713⟩, True.intro⟩, step387714⟩, True.intro⟩, step387715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225837 : Forces 13 101 12 [1,7,4,0,10,0,6,0,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step318831
  decide +kernel

theorem step147979 : Forces 13 101 11 [1,7,4,0,10,0,6,0,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step225837
  decide +kernel

theorem step147980 : Forces 13 101 11 [1,7,4,0,0,10,6,0,9,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step147981 : Forces 13 101 11 [1,7,4,0,0,0,6,10,9,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step147982 : Forces 13 101 11 [1,7,4,0,0,0,6,0,9,10,3,2] [] Required := by
  refine priced 20 [(1,p 0x54941c79a58a41842082102),(3,p 0x1321071e6962106),(1,p 0x4c841c7962908),(3,p 0x84207962108)] ?_
  decide +kernel

theorem step86564 : Forces 13 101 10 [1,7,4,0,0,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step147977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147978⟩, step147979⟩, step147980⟩, True.intro⟩, step147981⟩, True.intro⟩, step147982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86565 : Forces 13 101 10 [1,7,4,0,0,0,6,0,0,9,3,2] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step41915 : Forces 13 101 9 [1,7,4,0,0,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step86559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86560⟩, step86561⟩, step86562⟩, True.intro⟩, step86563⟩, step86564⟩, step86565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19042 : Forces 13 101 8 [1,7,4,0,0,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step41915
  decide +kernel

theorem step41916 : Forces 13 101 9 [1,0,4,7,0,0,6,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a2394814a3162882),(1,p 0x32ca64a0e44f18a4122082),(1,p 0x329a6420e3cd14a40e1882)] ?_
  decide +kernel

theorem step41917 : Forces 13 101 9 [1,8,4,7,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step41918 : Forces 13 101 9 [1,0,4,7,8,0,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(490,p 0x32cb25a0e44831439881cc3162882),(686,p 0x32ca64a0e447314318818c3162882),(99,p 0xcae990838f18c5122082)] ?_
  decide +kernel

theorem step86566 : Forces 13 101 10 [1,0,4,7,0,8,6,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step86567 : Forces 13 101 10 [1,9,4,7,0,8,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step86568 : Forces 13 101 10 [1,0,4,7,9,8,6,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step147983 : Forces 13 101 11 [1,0,4,7,0,8,6,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step147984 : Forces 13 101 11 [1,10,4,7,0,8,6,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step147985 : Forces 13 101 11 [1,0,4,7,10,8,6,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step147986 : Forces 13 101 11 [1,0,4,7,0,8,6,9,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step147987 : Forces 13 101 11 [1,0,4,7,0,8,6,9,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86569 : Forces 13 101 10 [1,0,4,7,0,8,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147984⟩, True.intro⟩, True.intro⟩, step147985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147986⟩, step147987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86570 : Forces 13 101 10 [1,0,4,7,0,8,6,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step86571 : Forces 13 101 10 [1,0,4,7,0,8,6,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step41919 : Forces 13 101 9 [1,0,4,7,0,8,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step86566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86567⟩, True.intro⟩, True.intro⟩, step86568⟩, True.intro⟩, True.intro⟩, step86569⟩, step86570⟩, step86571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86572 : Forces 13 101 10 [1,0,4,7,0,0,6,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step86573 : Forces 13 101 10 [1,9,4,7,0,0,6,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step86574 : Forces 13 101 10 [1,0,4,7,9,0,6,8,0,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x1964c4a0624e44831439881cc3162882),(454,p 0x1964a4a04a4e448314398818c3162882),(455,p 0x653252812938f18c5122082)] ?_
  decide +kernel

theorem step147988 : Forces 13 101 11 [1,0,4,7,0,9,6,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step147989 : Forces 13 101 11 [1,10,4,7,0,9,6,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step147990 : Forces 13 101 11 [1,0,4,7,10,9,6,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step318832 : Forces 13 101 13 [1,0,4,7,0,9,6,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step318833 : Forces 13 101 13 [1,12,4,7,0,9,6,8,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step318834 : Forces 13 101 13 [1,0,4,7,12,9,6,8,10,0,3,2] [] Required := by
  refine collision 2 5 5 8 23 ?_
  decide +kernel

theorem step318835 : Forces 13 101 13 [1,0,4,7,0,9,6,8,10,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step225838 : Forces 13 101 12 [1,0,4,7,0,9,6,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step318832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318833⟩, True.intro⟩, True.intro⟩, step318834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147991 : Forces 13 101 11 [1,0,4,7,0,9,6,8,10,0,3,2] [] Required := by
  refine advance 2 4 ?_ step225838
  decide +kernel

theorem step147992 : Forces 13 101 11 [1,0,4,7,0,9,6,8,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86575 : Forces 13 101 10 [1,0,4,7,0,9,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step147988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147989⟩, True.intro⟩, True.intro⟩, step147990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147991⟩, step147992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147993 : Forces 13 101 11 [1,0,4,7,0,0,6,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step147994 : Forces 13 101 11 [1,10,4,7,0,0,6,8,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step147995 : Forces 13 101 11 [1,0,4,7,10,0,6,8,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step318836 : Forces 13 101 13 [1,0,4,7,0,10,6,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step318837 : Forces 13 101 13 [1,12,4,7,0,10,6,8,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step318838 : Forces 13 101 13 [1,0,4,7,12,10,6,8,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step318839 : Forces 13 101 13 [1,0,4,7,0,10,6,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step225839 : Forces 13 101 12 [1,0,4,7,0,10,6,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step318836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318837⟩, True.intro⟩, True.intro⟩, step318838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147996 : Forces 13 101 11 [1,0,4,7,0,10,6,8,9,0,3,2] [] Required := by
  refine advance 2 4 ?_ step225839
  decide +kernel

theorem step147997 : Forces 13 101 11 [1,0,4,7,0,0,6,8,9,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a2394814a3162882),(1,p 0x44f18a4122082),(1,p 0x3cd14a40e1882)] ?_
  decide +kernel

theorem step86576 : Forces 13 101 10 [1,0,4,7,0,0,6,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step147993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147994⟩, True.intro⟩, True.intro⟩, step147995⟩, step147996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86577 : Forces 13 101 10 [1,0,4,7,0,0,6,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step41920 : Forces 13 101 9 [1,0,4,7,0,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step86572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86573⟩, True.intro⟩, True.intro⟩, step86574⟩, step86575⟩, True.intro⟩, True.intro⟩, step86576⟩, step86577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86578 : Forces 13 101 10 [1,0,4,7,0,0,6,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step86579 : Forces 13 101 10 [1,9,4,7,0,0,6,0,8,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1931492a4a0e4cf18a40a51852882942),(769,p 0x64c524992838f3462902946),(1539,p 0x8420318c)] ?_
  decide +kernel

theorem step86580 : Forces 13 101 10 [1,0,4,7,9,0,6,0,8,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x19314932620e4c831439881cc3162882),(1,p 0x19314932520e447314398818c3162882),(3,p 0x193149264a0e447314318818c3162882)] ?_
  decide +kernel

theorem step86581 : Forces 13 101 10 [1,0,4,7,0,9,6,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step147998 : Forces 13 101 11 [1,0,4,7,0,0,6,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step147999 : Forces 13 101 11 [1,10,4,7,0,0,6,9,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step148000 : Forces 13 101 11 [1,0,4,7,10,0,6,9,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step148001 : Forces 13 101 11 [1,0,4,7,0,10,6,9,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step148002 : Forces 13 101 11 [1,0,4,7,0,0,6,9,8,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86582 : Forces 13 101 10 [1,0,4,7,0,0,6,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step147998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147999⟩, True.intro⟩, True.intro⟩, step148000⟩, step148001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86583 : Forces 13 101 10 [1,0,4,7,0,0,6,0,8,9,3,2] [] Required := by
  refine priced 10002 [(357,p 0x64c41caa239481ca3162882),(179,p 0x64c41c8a239481ca3162882),(1071,p 0x22420e3cd14a40e1882),(357,p 0x890838f14a50e1882)] ?_
  decide +kernel

theorem step41921 : Forces 13 101 9 [1,0,4,7,0,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step86578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86579⟩, True.intro⟩, True.intro⟩, step86580⟩, step86581⟩, True.intro⟩, step86582⟩, True.intro⟩, step86583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41922 : Forces 13 101 9 [1,0,4,7,0,0,6,0,0,8,3,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step19043 : Forces 13 101 8 [1,0,4,7,0,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step41916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41917⟩, True.intro⟩, True.intro⟩, step41918⟩, step41919⟩, True.intro⟩, step41920⟩, step41921⟩, step41922⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
