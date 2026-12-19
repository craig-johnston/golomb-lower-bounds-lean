import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4908 : Forces 13 101 7 [1,0,0,0,2,0,5,0,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step4909 : Forces 13 101 7 [1,6,0,0,2,0,5,0,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step25684 : Forces 13 101 9 [1,0,6,0,2,0,5,0,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step108765 : Forces 13 101 11 [1,8,6,0,2,0,5,0,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step108766 : Forces 13 101 11 [1,8,6,10,2,0,5,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step108767 : Forces 13 101 11 [1,8,6,0,2,10,5,0,0,0,3,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step108768 : Forces 13 101 11 [1,8,6,0,2,0,5,10,0,0,3,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step175422 : Forces 13 101 12 [1,8,6,0,2,0,5,0,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175423 : Forces 13 101 12 [1,8,6,11,2,0,5,0,10,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step175424 : Forces 13 101 12 [1,8,6,0,2,11,5,0,10,0,3,4] [] Required := by
  refine priced 2 [(1,p 0x5a9444841c2908)] ?_
  decide +kernel

theorem step263488 : Forces 13 101 13 [1,8,6,0,2,0,5,11,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263489 : Forces 13 101 13 [1,8,6,12,2,0,5,11,10,0,3,4] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step263490 : Forces 13 101 13 [1,8,6,0,2,12,5,11,10,0,3,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step263491 : Forces 13 101 13 [1,8,6,0,2,0,5,11,10,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step175425 : Forces 13 101 12 [1,8,6,0,2,0,5,11,10,0,3,4] [] Required := by
  refine splitGap ?_ step263488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263489⟩, True.intro⟩, step263490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175426 : Forces 13 101 12 [1,8,6,0,2,0,5,0,10,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step108769 : Forces 13 101 11 [1,8,6,0,2,0,5,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step175422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175423⟩, True.intro⟩, step175424⟩, True.intro⟩, step175425⟩, True.intro⟩, step175426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108770 : Forces 13 101 11 [1,8,6,0,2,0,5,0,0,10,3,4] [] Required := by
  refine priced 4 [(1,p 0x2e990838f1cc5162906)] ?_
  decide +kernel

theorem step56629 : Forces 13 101 10 [1,8,6,0,2,0,5,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step108765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108766⟩, True.intro⟩, step108767⟩, True.intro⟩, step108768⟩, step108769⟩, step108770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25685 : Forces 13 101 9 [1,8,6,0,2,0,5,0,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step56629
  decide +kernel

theorem step25686 : Forces 13 101 9 [1,0,6,8,2,0,5,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step25687 : Forces 13 101 9 [1,0,6,0,2,8,5,0,0,0,3,4] [] Required := by
  refine priced 10006 [(455,p 0x32cb25a0e250612828f1c831a3082),(227,p 0x19653250710830b14830e1882),(682,p 0xcaa990838b14830e1882),(454,p 0x174d121070e1882)] ?_
  decide +kernel

theorem step56630 : Forces 13 101 10 [1,0,6,0,2,0,5,8,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step175427 : Forces 13 101 12 [1,9,6,0,2,0,5,8,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175428 : Forces 13 101 12 [1,9,6,11,2,0,5,8,0,0,3,4] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step175429 : Forces 13 101 12 [1,9,6,0,2,11,5,8,0,0,3,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step175430 : Forces 13 101 12 [1,9,6,0,2,0,5,8,11,0,3,4] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e4c931478e41852082902),(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step263492 : Forces 13 101 13 [1,9,6,0,2,0,5,8,0,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step263493 : Forces 13 101 13 [1,9,6,12,2,0,5,8,0,11,3,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step263494 : Forces 13 101 13 [1,9,6,0,2,12,5,8,0,11,3,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step263495 : Forces 13 101 13 [1,9,6,0,2,0,5,8,12,11,3,4] [] Required := by
  refine priced 4 [(1,p 0xf1cc5162906)] ?_
  decide +kernel

theorem step175431 : Forces 13 101 12 [1,9,6,0,2,0,5,8,0,11,3,4] [] Required := by
  refine splitGap ?_ step263492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263493⟩, True.intro⟩, step263494⟩, True.intro⟩, True.intro⟩, step263495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108771 : Forces 13 101 11 [1,9,6,0,2,0,5,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step175427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175428⟩, True.intro⟩, step175429⟩, True.intro⟩, True.intro⟩, step175430⟩, step175431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56631 : Forces 13 101 10 [1,9,6,0,2,0,5,8,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step108771
  decide +kernel

theorem step56632 : Forces 13 101 10 [1,0,6,9,2,0,5,8,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step56633 : Forces 13 101 10 [1,0,6,0,2,9,5,8,0,0,3,4] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step56634 : Forces 13 101 10 [1,0,6,0,2,0,5,8,9,0,3,4] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step108772 : Forces 13 101 11 [1,0,6,0,2,0,5,8,0,9,3,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step108773 : Forces 13 101 11 [1,10,6,0,2,0,5,8,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step108774 : Forces 13 101 11 [1,0,6,10,2,0,5,8,0,9,3,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step108775 : Forces 13 101 11 [1,0,6,0,2,10,5,8,0,9,3,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step108776 : Forces 13 101 11 [1,0,6,0,2,0,5,8,10,9,3,4] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step56635 : Forces 13 101 10 [1,0,6,0,2,0,5,8,0,9,3,4] [] Required := by
  refine splitGap ?_ step108772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step108773⟩, True.intro⟩, step108774⟩, True.intro⟩, step108775⟩, True.intro⟩, True.intro⟩, step108776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25688 : Forces 13 101 9 [1,0,6,0,2,0,5,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step56630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56631⟩, True.intro⟩, step56632⟩, True.intro⟩, step56633⟩, True.intro⟩, True.intro⟩, step56634⟩, step56635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56636 : Forces 13 101 10 [1,0,6,0,2,0,5,0,8,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step175432 : Forces 13 101 12 [1,9,6,0,2,0,5,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175433 : Forces 13 101 12 [1,9,6,11,2,0,5,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step175434 : Forces 13 101 12 [1,9,6,0,2,11,5,0,8,0,3,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step175435 : Forces 13 101 12 [1,9,6,0,2,0,5,11,8,0,3,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step175436 : Forces 13 101 12 [1,9,6,0,2,0,5,0,8,11,3,4] [] Required := by
  refine priced 10 [(1,p 0x264a0e44731458a41842082102),(1,p 0x99283911cc5162906)] ?_
  decide +kernel

theorem step108777 : Forces 13 101 11 [1,9,6,0,2,0,5,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step175432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175433⟩, True.intro⟩, step175434⟩, True.intro⟩, step175435⟩, True.intro⟩, step175436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56637 : Forces 13 101 10 [1,9,6,0,2,0,5,0,8,0,3,4] [] Required := by
  refine advance 0 2 ?_ step108777
  decide +kernel

theorem step56638 : Forces 13 101 10 [1,0,6,9,2,0,5,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step56639 : Forces 13 101 10 [1,0,6,0,2,9,5,0,8,0,3,4] [] Required := by
  refine priced 10000 [(217,p 0x193149325a0e250612828f1c831a3082),(218,p 0x19314932520e250612828f1c831a3082),(217,p 0x19314932520e250612828f1c83162882),(652,p 0x192d4926420e14840e1882),(653,p 0xa1082)] ?_
  decide +kernel

theorem step56640 : Forces 13 101 10 [1,0,6,0,2,0,5,9,8,0,3,4] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step56641 : Forces 13 101 10 [1,0,6,0,2,0,5,0,8,9,3,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step25689 : Forces 13 101 9 [1,0,6,0,2,0,5,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step56636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56637⟩, True.intro⟩, step56638⟩, True.intro⟩, step56639⟩, True.intro⟩, step56640⟩, True.intro⟩, step56641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25690 : Forces 13 101 9 [1,0,6,0,2,0,5,0,0,8,3,4] [] Required := by
  refine priced 4 [(1,p 0x174c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step11659 : Forces 13 101 8 [1,0,6,0,2,0,5,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step25684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25685⟩, True.intro⟩, step25686⟩, True.intro⟩, step25687⟩, True.intro⟩, step25688⟩, step25689⟩, step25690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4910 : Forces 13 101 7 [1,0,6,0,2,0,5,0,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11659
  decide +kernel

theorem step4911 : Forces 13 101 7 [1,0,0,6,2,0,5,0,0,0,3,4] [] Required := by
  refine priced 9998 [(238,p 0x65964c41ca92628931079e3882),(476,p 0x6595ca41c89062873105962882),(238,p 0x65954a41c88e62873105962882),(715,p 0x294a0a1082)] ?_
  decide +kernel

theorem step4912 : Forces 13 101 7 [1,0,0,0,2,6,5,0,0,0,3,4] [] Required := by
  refine priced 10001 [(238,p 0x65964c41c620c2d052689e3882),(417,p 0x6594c941c420c21051e68e1882),(357,p 0x1955321071638e1882),(238,p 0x1955121071638e1882),(357,p 0x194d121071638e1882),(328,p 0x25291638a1082),(505,p 0x94a438a1082)] ?_
  decide +kernel

theorem step25691 : Forces 13 101 9 [1,0,0,0,2,0,5,6,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step108778 : Forces 13 101 11 [1,8,0,0,2,0,5,6,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step263496 : Forces 13 101 13 [1,8,10,0,2,0,5,6,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step263497 : Forces 13 101 13 [1,8,10,12,2,0,5,6,0,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x32c98940b49c99062883103986)] ?_
  decide +kernel

theorem step263498 : Forces 13 101 13 [1,8,10,0,2,12,5,6,0,0,3,4] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step263499 : Forces 13 101 13 [1,8,10,0,2,0,5,6,12,0,3,4] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step263500 : Forces 13 101 13 [1,8,10,0,2,0,5,6,0,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step175437 : Forces 13 101 12 [1,8,10,0,2,0,5,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step263496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263497⟩, True.intro⟩, step263498⟩, True.intro⟩, True.intro⟩, step263499⟩, step263500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108779 : Forces 13 101 11 [1,8,10,0,2,0,5,6,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step175437
  decide +kernel

theorem step108780 : Forces 13 101 11 [1,8,0,10,2,0,5,6,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step108781 : Forces 13 101 11 [1,8,0,0,2,10,5,6,0,0,3,4] [] Required := by
  refine priced 9999 [(833,p 0xcb26250252712930f2c518828c2),(834,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step108782 : Forces 13 101 11 [1,8,0,0,2,0,5,6,10,0,3,4] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c99262913c518828c2)] ?_
  decide +kernel

theorem step108783 : Forces 13 101 11 [1,8,0,0,2,0,5,6,0,10,3,4] [] Required := by
  refine priced 9999 [(441,p 0xc98940c49c992629134518828c2),(294,p 0xc98940b49c890629134518828c2),(589,p 0x94a478c628b1c318818c2),(882,p 0x18c6)] ?_
  decide +kernel

theorem step56642 : Forces 13 101 10 [1,8,0,0,2,0,5,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step108778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108779⟩, step108780⟩, True.intro⟩, step108781⟩, True.intro⟩, True.intro⟩, step108782⟩, step108783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25692 : Forces 13 101 9 [1,8,0,0,2,0,5,6,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step56642
  decide +kernel

theorem step25693 : Forces 13 101 9 [1,0,8,0,2,0,5,6,0,0,3,4] [] Required := by
  refine priced 9997 [(636,p 0x32c98940c49c99262911c83162882),(91,p 0x32c96940949c890628f1883162882),(182,p 0x194c94a088e628b14830e1882),(1091,p 0x294a0a1082)] ?_
  decide +kernel

theorem step25694 : Forces 13 101 9 [1,0,0,8,2,0,5,6,0,0,3,4] [] Required := by
  refine priced 50 [(3,p 0x32c98940c49c89062883106962882),(2,p 0x32c94940949c89062883106962882)] ?_
  decide +kernel

theorem step25695 : Forces 13 101 9 [1,0,0,0,2,8,5,6,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25261e5962882),(1,p 0xcb24a5025271a4922082),(1,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step25696 : Forces 13 101 9 [1,0,0,0,2,0,5,6,8,0,3,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a39324c5226962882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step25697 : Forces 13 101 9 [1,0,0,0,2,0,5,6,0,8,3,4] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step11660 : Forces 13 101 8 [1,0,0,0,2,0,5,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step25691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25692⟩, step25693⟩, step25694⟩, True.intro⟩, step25695⟩, True.intro⟩, True.intro⟩, step25696⟩, step25697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4913 : Forces 13 101 7 [1,0,0,0,2,0,5,6,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11660
  decide +kernel

theorem step25698 : Forces 13 101 9 [1,0,0,0,2,0,5,0,6,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step108784 : Forces 13 101 11 [1,8,0,0,2,0,5,0,6,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175438 : Forces 13 101 12 [1,8,10,0,2,0,5,0,6,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175439 : Forces 13 101 12 [1,8,10,11,2,0,5,0,6,0,3,4] [] Required := by
  refine priced 10002 [(247,p 0xc98a499310726498a1cc40c61863083182),(123,p 0xc98a499250726498a1cc40c61863083182),(247,p 0x32629264941c99262873103186),(618,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step175440 : Forces 13 101 12 [1,8,10,0,2,11,5,0,6,0,3,4] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step175441 : Forces 13 101 12 [1,8,10,0,2,0,5,11,6,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step175442 : Forces 13 101 12 [1,8,10,0,2,0,5,0,6,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step108785 : Forces 13 101 11 [1,8,10,0,2,0,5,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step175438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175439⟩, True.intro⟩, step175440⟩, True.intro⟩, step175441⟩, True.intro⟩, step175442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108786 : Forces 13 101 11 [1,8,0,10,2,0,5,0,6,0,3,4] [] Required := by
  refine priced 10000 [(200,p 0x19314932620e4c931441883c518828c2),(533,p 0x1931492e520e44831439882c518828c2),(167,p 0x193149264a0e44831439882c518828c2),(300,p 0x193149264a0e3c731439882c318818c2)] ?_
  decide +kernel

theorem step108787 : Forces 13 101 11 [1,8,0,0,2,10,5,0,6,0,3,4] [] Required := by
  refine priced 17 [(1,p 0x193149325a0e250612828f3c518828c2),(1,p 0x64c524992838d2c318818c2)] ?_
  decide +kernel

theorem step108788 : Forces 13 101 11 [1,8,0,0,2,0,5,10,6,0,3,4] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c99262913c518828c2)] ?_
  decide +kernel

theorem step108789 : Forces 13 101 11 [1,8,0,0,2,0,5,0,6,10,3,4] [] Required := by
  refine priced 10000 [(833,p 0x5ca41c890628f2c518828c2),(417,p 0x4c941c78e628b1c318818c2),(417,p 0x44841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step56643 : Forces 13 101 10 [1,8,0,0,2,0,5,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step108784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108785⟩, step108786⟩, True.intro⟩, step108787⟩, True.intro⟩, step108788⟩, True.intro⟩, step108789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25699 : Forces 13 101 9 [1,8,0,0,2,0,5,0,6,0,3,4] [] Required := by
  refine advance 0 2 ?_ step56643
  decide +kernel

theorem step25700 : Forces 13 101 9 [1,0,8,0,2,0,5,0,6,0,3,4] [] Required := by
  refine priced 33 [(1,p 0x32629264b41c992628f1c831a3082),(1,p 0x32629264a41c992628f1883162882),(2,p 0x3262924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step25701 : Forces 13 101 9 [1,0,0,8,2,0,5,0,6,0,3,4] [] Required := by
  refine priced 10002 [(167,p 0x32629264941c99062873106962882),(666,p 0x32629264941c99062873105962882),(167,p 0x32629254941c89062873105962882),(167,p 0x3262924c841c78e628731058e1882)] ?_
  decide +kernel

theorem step25702 : Forces 13 101 9 [1,0,0,0,2,8,5,0,6,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c21051e58e1882),(1666,p 0x38a1082)] ?_
  decide +kernel

theorem step25703 : Forces 13 101 9 [1,0,0,0,2,0,5,8,6,0,3,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a39324c5226962882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step25704 : Forces 13 101 9 [1,0,0,0,2,0,5,0,6,8,3,4] [] Required := by
  refine priced 10002 [(75,p 0xc94839320c51e6962882),(298,p 0xc94839320c51e5962882),(75,p 0xc92839320c51e5962882),(74,p 0xc92839120c51e5962882),(299,p 0xc92839120c51a5962882),(75,p 0xa90839120c51a5961882),(149,p 0x990838f1cc51a38e1882),(373,p 0x890838f1cc51638e1882),(149,p 0x10840f18c51638e1882),(75,p 0xa1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step11661 : Forces 13 101 8 [1,0,0,0,2,0,5,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step25698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25699⟩, step25700⟩, step25701⟩, True.intro⟩, step25702⟩, True.intro⟩, step25703⟩, True.intro⟩, step25704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4914 : Forces 13 101 7 [1,0,0,0,2,0,5,0,6,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11661
  decide +kernel

theorem step4915 : Forces 13 101 7 [1,0,0,0,2,0,5,0,0,6,3,4] [] Required := by
  refine priced 10000 [(417,p 0x32c96839120c51e5962882),(416,p 0x32b94839120c51e5962882),(417,p 0x2e890838f1cc51638e1882),(417,p 0x26890838f1cc51638e1882)] ?_
  decide +kernel

theorem step1809 : Forces 13 101 6 [1,0,0,0,2,0,5,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step4908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4909⟩, step4910⟩, step4911⟩, True.intro⟩, step4912⟩, True.intro⟩, step4913⟩, step4914⟩, step4915⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
