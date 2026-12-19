import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10108 : Forces 13 101 7 [4,0,0,0,0,1,0,0,0,0,3,2] [6] Required := by
  refine priced 18 [(1,p 0x196594c939889e5962882),(1,p 0x196534c839879a4922082),(1,p 0x194d344739869638e1882)] ?_
  decide +kernel

theorem step21475 : Forces 13 101 8 [4,6,0,0,0,1,0,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48874 : Forces 13 101 9 [4,6,7,0,0,1,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62278a41852082902),(1,p 0x6594d320e61e68841842082102),(1,p 0x6534d11ce61a2908)] ?_
  decide +kernel

theorem step48875 : Forces 13 101 9 [4,6,7,8,0,1,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x32cb299273111ca40c51862883142),(1111,p 0x6594d320e61e3148),(278,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step48876 : Forces 13 101 9 [4,6,7,0,8,1,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x32cb2992730939478c41862083102),(1333,p 0x194d13c73982108),(333,p 0x2689e39cc),(1000,p 0x4210)] ?_
  decide +kernel

theorem step48877 : Forces 13 101 9 [4,6,7,0,0,1,8,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d3210710830f24420c2104),(1,p 0x55321081a2108),(1,p 0x4a52)] ?_
  decide +kernel

theorem step99563 : Forces 13 101 10 [4,6,7,0,0,1,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step99564 : Forces 13 101 10 [4,6,7,9,0,1,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xcb262504c939888c520628c3144),(834,p 0xca64a50448398314a)] ?_
  decide +kernel

theorem step99565 : Forces 13 101 10 [4,6,7,0,9,1,0,8,0,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99566 : Forces 13 101 10 [4,6,7,0,0,1,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step99567 : Forces 13 101 10 [4,6,7,0,0,1,0,8,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step99568 : Forces 13 101 10 [4,6,7,0,0,1,0,8,0,9,3,2] [] Required := by
  refine priced 10000 [(714,p 0xc98941324e62268c41862082102),(715,p 0x4c94a0890730d24420c2104),(714,p 0x992940f1ce61a2108)] ?_
  decide +kernel

theorem step48878 : Forces 13 101 9 [4,6,7,0,0,1,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step99563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99564⟩, step99565⟩, True.intro⟩, step99566⟩, True.intro⟩, step99567⟩, step99568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99569 : Forces 13 101 10 [4,6,7,0,0,1,0,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step99570 : Forces 13 101 10 [4,6,7,9,0,1,0,0,8,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72903146)] ?_
  decide +kernel

theorem step99571 : Forces 13 101 10 [4,6,7,0,9,1,0,0,8,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99572 : Forces 13 101 10 [4,6,7,0,0,1,9,0,8,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step99573 : Forces 13 101 10 [4,6,7,0,0,1,0,9,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step99574 : Forces 13 101 10 [4,6,7,0,0,1,0,0,8,9,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step48879 : Forces 13 101 9 [4,6,7,0,0,1,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step99569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99570⟩, step99571⟩, True.intro⟩, step99572⟩, step99573⟩, True.intro⟩, step99574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48880 : Forces 13 101 9 [4,6,7,0,0,1,0,0,0,8,3,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step21476 : Forces 13 101 8 [4,6,7,0,0,1,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step48874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48875⟩, step48876⟩, True.intro⟩, step48877⟩, step48878⟩, step48879⟩, step48880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48881 : Forces 13 101 9 [4,6,0,7,0,1,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step48882 : Forces 13 101 9 [4,6,8,7,0,1,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x32cb299273111ca40c51862883142),(1111,p 0x6594d320e61e3148),(278,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step48883 : Forces 13 101 9 [4,6,0,7,8,1,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(220,p 0x32cb2992730839441c83c618830c2),(659,p 0x32cb2992730839439c82c518828c2),(220,p 0x32ca6890730739439c824418818c2),(110,p 0x329a278e730739418c6)] ?_
  decide +kernel

theorem step48884 : Forces 13 101 9 [4,6,0,7,0,1,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(714,p 0x32caa4a0e250622394834418820c2),(715,p 0x32ca64a0e21061e314824418820c2),(714,p 0xa5284210)] ?_
  decide +kernel

theorem step99575 : Forces 13 101 10 [4,6,0,7,0,1,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99576 : Forces 13 101 10 [4,6,9,7,0,1,0,8,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step99577 : Forces 13 101 10 [4,6,0,7,9,1,0,8,0,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99578 : Forces 13 101 10 [4,6,0,7,0,1,9,8,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step99579 : Forces 13 101 10 [4,6,0,7,0,1,0,8,9,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e622314834418820c2)] ?_
  decide +kernel

theorem step99580 : Forces 13 101 10 [4,6,0,7,0,1,0,8,0,9,3,2] [] Required := by
  refine priced 5 [(1,p 0xc92941120e61e314824418818c2)] ?_
  decide +kernel

theorem step48885 : Forces 13 101 9 [4,6,0,7,0,1,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step99575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99576⟩, True.intro⟩, step99577⟩, True.intro⟩, step99578⟩, True.intro⟩, step99579⟩, step99580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48886 : Forces 13 101 9 [4,6,0,7,0,1,0,0,8,0,3,2] [] Required := by
  refine priced 10001 [(167,p 0x32629265324e622394834618830c2),(500,p 0x32629265324e622394834418820c2),(666,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step48887 : Forces 13 101 9 [4,6,0,7,0,1,0,0,0,8,3,2] [] Required := by
  refine priced 10 [(1,p 0x1955120e61e314824418820c2),(1,p 0x174d120e61e314824318818c2)] ?_
  decide +kernel

theorem step21477 : Forces 13 101 8 [4,6,0,7,0,1,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step48881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48882⟩, True.intro⟩, step48883⟩, True.intro⟩, step48884⟩, step48885⟩, step48886⟩, step48887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21478 : Forces 13 101 8 [4,6,0,0,7,1,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(444,p 0x65965324e612728f34618830c2),(889,p 0x6594d120e60e728d24318818c2),(223,p 0x6534d120e60e728d1c318818c2),(222,p 0x4c842018c6),(222,p 0x842018c6)] ?_
  decide +kernel

theorem step21479 : Forces 13 101 8 [4,6,0,0,0,1,7,0,0,0,3,2] [] Required := by
  refine priced 10002 [(244,p 0x65964c41c620c4d13c718838c2),(732,p 0x6594c941c420c3cd24418820c2),(244,p 0x6574c841c420c3cd24318818c2),(243,p 0x6534c841c420c3c924318818c2)] ?_
  decide +kernel

theorem step48888 : Forces 13 101 9 [4,6,0,0,0,1,0,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99581 : Forces 13 101 10 [4,6,8,0,0,1,0,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step99582 : Forces 13 101 10 [4,6,8,9,0,1,0,7,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xcb262504c939888c520628c3144),(834,p 0xca64a50448398314a)] ?_
  decide +kernel

theorem step99583 : Forces 13 101 10 [4,6,8,0,9,1,0,7,0,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99584 : Forces 13 101 10 [4,6,8,0,0,1,9,7,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step99585 : Forces 13 101 10 [4,6,8,0,0,1,0,7,9,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e62268c41842082102)] ?_
  decide +kernel

theorem step99586 : Forces 13 101 10 [4,6,8,0,0,1,0,7,0,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step48889 : Forces 13 101 9 [4,6,8,0,0,1,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step99581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99582⟩, step99583⟩, True.intro⟩, step99584⟩, True.intro⟩, step99585⟩, step99586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99587 : Forces 13 101 10 [4,6,0,8,0,1,0,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99588 : Forces 13 101 10 [4,6,9,8,0,1,0,7,0,0,3,2] [] Required := by
  refine priced 50 [(3,p 0xcb262504c939888e520628c3144),(1,p 0x65931282649cc3c62903146),(1,p 0x32b92941120e61a3148),(3,p 0xca64a50448398314a)] ?_
  decide +kernel

theorem step99589 : Forces 13 101 10 [4,6,0,8,9,1,0,7,0,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99590 : Forces 13 101 10 [4,6,0,8,0,1,9,7,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step99591 : Forces 13 101 10 [4,6,0,8,0,1,0,7,9,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e622314834418820c2)] ?_
  decide +kernel

theorem step253047 : Forces 13 101 12 [4,6,0,8,0,1,0,7,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step253048 : Forces 13 101 12 [4,6,11,8,0,1,0,7,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0xc94941120e61e3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step253049 : Forces 13 101 12 [4,6,0,8,11,1,0,7,0,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step253050 : Forces 13 101 12 [4,6,0,8,0,1,11,7,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step253051 : Forces 13 101 12 [4,6,0,8,0,1,0,7,11,9,3,2] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165667 : Forces 13 101 11 [4,6,0,8,0,1,0,7,0,9,3,2] [] Required := by
  refine splitGap ?_ step253047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253048⟩, True.intro⟩, step253049⟩, True.intro⟩, step253050⟩, True.intro⟩, step253051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99592 : Forces 13 101 10 [4,6,0,8,0,1,0,7,0,9,3,2] [] Required := by
  refine advance 0 2 ?_ step165667
  decide +kernel

theorem step48890 : Forces 13 101 9 [4,6,0,8,0,1,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step99587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99588⟩, True.intro⟩, step99589⟩, True.intro⟩, step99590⟩, True.intro⟩, step99591⟩, step99592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253052 : Forces 13 101 12 [4,6,0,0,8,1,0,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step349029 : Forces 13 101 13 [4,6,11,0,8,1,0,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step349030 : Forces 13 101 13 [4,6,11,12,8,1,0,7,0,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step349031 : Forces 13 101 13 [4,6,11,0,8,1,12,7,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step349032 : Forces 13 101 13 [4,6,11,0,8,1,0,7,12,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520992730939478c41862082102),(278,p 0xc98a48c520992730939478c41842082102),(555,p 0xc98a48c520992730839468c41842082102)] ?_
  decide +kernel

theorem step349033 : Forces 13 101 13 [4,6,11,0,8,1,0,7,0,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step253053 : Forces 13 101 12 [4,6,11,0,8,1,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step349029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step349030⟩, True.intro⟩, True.intro⟩, step349031⟩, True.intro⟩, step349032⟩, step349033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253054 : Forces 13 101 12 [4,6,0,11,8,1,0,7,0,0,3,2] [] Required := by
  refine priced 10000 [(263,p 0x1964c4a0a94730939441c834618830c2),(395,p 0x1964c4a0992730839441c834618830c2),(263,p 0x1964c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step253055 : Forces 13 101 12 [4,6,0,0,8,1,11,7,0,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x1964c4a0624e292612929134618828c2),(454,p 0x653252812938b24418818c2),(909,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step253056 : Forces 13 101 12 [4,6,0,0,8,1,0,7,11,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x19314918a41528e612728f34618830c2),(263,p 0x19314918a41324e612728f34418820c2),(527,p 0x19314918a41324e610728d34418820c2)] ?_
  decide +kernel

theorem step253057 : Forces 13 101 12 [4,6,0,0,8,1,0,7,0,11,3,2] [] Required := by
  refine priced 40 [(2,p 0xc98941324e610728f34618820c2),(1,p 0xc98941324e610728d34418820c2),(2,p 0xb92941120e60e728d24318818c2),(2,p 0x4a523c739848e18c4)] ?_
  decide +kernel

theorem step165668 : Forces 13 101 11 [4,6,0,0,8,1,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step253052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253053⟩, step253054⟩, True.intro⟩, True.intro⟩, step253055⟩, True.intro⟩, step253056⟩, step253057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99593 : Forces 13 101 10 [4,6,0,0,8,1,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step165668
  decide +kernel

theorem step48891 : Forces 13 101 9 [4,6,0,0,8,1,0,7,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step99593
  decide +kernel

theorem step48892 : Forces 13 101 9 [4,6,0,0,0,1,8,7,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32c94940949c4a4c44f24418820c2),(1,p 0xca64a5034b1c318818c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step48893 : Forces 13 101 9 [4,6,0,0,0,1,0,7,8,0,3,2] [] Required := by
  refine priced 10003 [(233,p 0x32629231482a51cc4cf34618830c2),(697,p 0x32629231482649cc44d34418820c2),(233,p 0x32529229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step48894 : Forces 13 101 9 [4,6,0,0,0,1,0,7,0,8,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x1929282241cc3cd24418818c2),(1428,p 0x12948f1ce61a48e18c4)] ?_
  decide +kernel

theorem step21480 : Forces 13 101 8 [4,6,0,0,0,1,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step48888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48889⟩, step48890⟩, step48891⟩, True.intro⟩, step48892⟩, True.intro⟩, step48893⟩, step48894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48895 : Forces 13 101 9 [4,6,0,0,0,1,0,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99594 : Forces 13 101 10 [4,6,8,0,0,1,0,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step99595 : Forces 13 101 10 [4,6,8,9,0,1,0,0,7,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72903146)] ?_
  decide +kernel

theorem step99596 : Forces 13 101 10 [4,6,8,0,9,1,0,0,7,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99597 : Forces 13 101 10 [4,6,8,0,0,1,9,0,7,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step99598 : Forces 13 101 10 [4,6,8,0,0,1,0,9,7,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e62268c41842082102)] ?_
  decide +kernel

theorem step99599 : Forces 13 101 10 [4,6,8,0,0,1,0,0,7,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step48896 : Forces 13 101 9 [4,6,8,0,0,1,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step99594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99595⟩, step99596⟩, True.intro⟩, step99597⟩, step99598⟩, True.intro⟩, step99599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48897 : Forces 13 101 9 [4,6,0,8,0,1,0,0,7,0,3,2] [] Required := by
  refine priced 10001 [(167,p 0x32629265324e622394834618830c2),(500,p 0x32629265324e622394834418820c2),(666,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step48898 : Forces 13 101 9 [4,6,0,0,8,1,0,0,7,0,3,2] [] Required := by
  refine priced 9997 [(588,p 0x32629265528e612728f34618830c2),(588,p 0x3262924d120e60e728d24318818c2),(589,p 0x18c6)] ?_
  decide +kernel

theorem step48899 : Forces 13 101 9 [4,6,0,0,0,1,8,0,7,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x32629254941c4a0c44f34418820c2),(1,p 0x32629254941c4a0c44f24418820c2),(4,p 0x3262924c941c4a0c3cd24418820c2),(2,p 0x14a50629418c6)] ?_
  decide +kernel

theorem step48900 : Forces 13 101 9 [4,6,0,0,0,1,0,8,7,0,3,2] [] Required := by
  refine priced 10003 [(233,p 0x32629231482a51cc4cf34618830c2),(697,p 0x32629231482649cc44d34418820c2),(233,p 0x32529229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step48901 : Forces 13 101 9 [4,6,0,0,0,1,0,0,7,8,3,2] [] Required := by
  refine priced 40 [(3,p 0xca649cc3cd24418820c2),(1,p 0x9a641cc3cd24418820c2),(4,p 0x99e39cc3cd24318818c2)] ?_
  decide +kernel

theorem step21481 : Forces 13 101 8 [4,6,0,0,0,1,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step48895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48896⟩, step48897⟩, step48898⟩, True.intro⟩, step48899⟩, step48900⟩, True.intro⟩, step48901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21482 : Forces 13 101 8 [4,6,0,0,0,1,0,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step10109 : Forces 13 101 7 [4,6,0,0,0,1,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21476⟩, step21477⟩, step21478⟩, True.intro⟩, step21479⟩, step21480⟩, step21481⟩, step21482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21483 : Forces 13 101 8 [4,0,6,0,0,1,0,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step48902 : Forces 13 101 9 [4,7,6,0,0,1,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62278a41852082902),(1,p 0x6594d320e61e68841842082102),(1,p 0x6534d11ce61a2908)] ?_
  decide +kernel

theorem step48903 : Forces 13 101 9 [4,7,6,8,0,1,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x32cb299273111ca40c51862883142),(1111,p 0x6594d320e61e3148),(278,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step48904 : Forces 13 101 9 [4,7,6,0,8,1,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x32cb2992730939478c41862083102),(1333,p 0x194d13c73982108),(333,p 0x2689e39cc),(1000,p 0x4210)] ?_
  decide +kernel

theorem step48905 : Forces 13 101 9 [4,7,6,0,0,1,8,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d3210710830f24420c2104),(1,p 0x55321081a2108),(1,p 0x4a52)] ?_
  decide +kernel

theorem step48906 : Forces 13 101 9 [4,7,6,0,0,1,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x32c98941324e62268c41862082102),(834,p 0xca64a504483986922106)] ?_
  decide +kernel

theorem step99600 : Forces 13 101 10 [4,7,6,0,0,1,0,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step99601 : Forces 13 101 10 [4,7,6,9,0,1,0,0,8,0,3,2] [] Required := by
  refine priced 10000 [(465,p 0xc98a4994c939888e520628c3144),(233,p 0x32629255324e61e3148),(465,p 0x3262924d320e61e3148),(697,p 0x16a5133c7398314a)] ?_
  decide +kernel

theorem step99602 : Forces 13 101 10 [4,7,6,0,9,1,0,0,8,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0x19314932992730939478c41862083102),(715,p 0xc94a4933c73982108),(714,p 0xa52889e39cc)] ?_
  decide +kernel

theorem step99603 : Forces 13 101 10 [4,7,6,0,0,1,9,0,8,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e68841842082102),(833,p 0x314a)] ?_
  decide +kernel

theorem step99604 : Forces 13 101 10 [4,7,6,0,0,1,0,9,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step99605 : Forces 13 101 10 [4,7,6,0,0,1,0,0,8,9,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step48907 : Forces 13 101 9 [4,7,6,0,0,1,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step99600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99601⟩, step99602⟩, True.intro⟩, step99603⟩, step99604⟩, True.intro⟩, step99605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48908 : Forces 13 101 9 [4,7,6,0,0,1,0,0,0,8,3,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step21484 : Forces 13 101 8 [4,7,6,0,0,1,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step48902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48903⟩, step48904⟩, True.intro⟩, step48905⟩, step48906⟩, step48907⟩, step48908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21485 : Forces 13 101 8 [4,0,6,7,0,1,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(83,p 0x65965930e62241481ca31a3082),(167,p 0x65965324e62241481ca31a3082),(250,p 0x65965324e61e314818a3122082),(500,p 0x32ca6990730f18a4122082),(500,p 0x32aa6890730d18a4122082)] ?_
  decide +kernel

theorem step21486 : Forces 13 101 8 [4,0,6,0,7,1,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(164,p 0x65965528e612728f1c831a3082),(246,p 0x65965324e612728f18831a3082),(492,p 0x6595d324e610728d1883122082),(573,p 0xca689e39cc10840e1882),(164,p 0x5d344f1ce60e1882)] ?_
  decide +kernel

theorem step21487 : Forces 13 101 8 [4,0,6,0,0,1,7,0,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6594c941c4a0c44d1883122082),(1,p 0x6594c941c420c3cb1483122082),(1,p 0x6554c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step21488 : Forces 13 101 8 [4,0,6,0,0,1,0,7,0,0,3,2] [] Required := by
  refine priced 10001 [(323,p 0x65931282649cc44f18831a3082),(537,p 0x65931282649cc44d1883122082),(645,p 0x65325282241cc34910830e1882),(108,p 0x1925291e39cc34910830e1882)] ?_
  decide +kernel

theorem step21489 : Forces 13 101 8 [4,0,6,0,0,1,0,0,7,0,3,2] [] Required := by
  refine priced 10002 [(714,p 0x64c524ba649cc44d1883122082),(357,p 0x64c5249a649cc3cd1883122082),(358,p 0x64c5249a241cc3cd10830e1882)] ?_
  decide +kernel

theorem step21490 : Forces 13 101 8 [4,0,6,0,0,1,0,0,0,7,3,2] [] Required := by
  refine priced 10001 [(667,p 0x32ca649cc44d1883122082),(333,p 0x32aa241cc3cd1883122082),(333,p 0x2a8a241cc3c910830e1882),(667,p 0x2689e39cc34910830e1882)] ?_
  decide +kernel

theorem step10110 : Forces 13 101 7 [4,0,6,0,0,1,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21484⟩, True.intro⟩, step21485⟩, step21486⟩, True.intro⟩, step21487⟩, step21488⟩, step21489⟩, step21490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10111 : Forces 13 101 7 [4,0,0,6,0,1,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(714,p 0xcb2ca649cc4472906922082),(476,p 0xcb29a241cc3c62904922082),(239,p 0xca69a241cc3c62904922082)] ?_
  decide +kernel

theorem step10112 : Forces 13 101 7 [4,0,0,0,6,1,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(435,p 0xcb2ca649cc24e51e69a3082),(217,p 0xcb2aa649cc20e51a6921882),(652,p 0xcb29a241cc1ce51a48e1882),(218,p 0xca689e39cc1ce51238e1882)] ?_
  decide +kernel

theorem step10113 : Forces 13 101 7 [4,0,0,0,0,1,6,0,0,0,3,2] [] Required := by
  refine priced 9999 [(159,p 0xcb2c98838c418ca689e3882),(39,p 0xcb2c98838c4189a289e3882),(953,p 0xcb2992838841879a4922082),(278,p 0xca6890838841879248e1882)] ?_
  decide +kernel

theorem step21491 : Forces 13 101 8 [4,0,0,0,0,1,0,6,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step48909 : Forces 13 101 9 [4,7,0,0,0,1,0,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48910 : Forces 13 101 9 [4,7,8,0,0,1,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x32c98941324e62268c41862082102),(834,p 0xca64a504483986922106)] ?_
  decide +kernel

theorem step48911 : Forces 13 101 9 [4,7,0,8,0,1,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(811,p 0x32c98941324e622394834418820c2),(135,p 0x32c94941120e61a314824418820c2),(540,p 0x32992941120e61a314824418818c2)] ?_
  decide +kernel

theorem step48912 : Forces 13 101 9 [4,7,0,0,8,1,0,6,0,0,3,2] [] Required := by
  refine priced 10001 [(323,p 0x32c98941324e610728f34618820c2),(483,p 0x32c98941324e610728d34418820c2),(646,p 0x32a92941120e60e728d24318818c2),(161,p 0xa52818c6)] ?_
  decide +kernel

theorem step48913 : Forces 13 101 9 [4,7,0,0,0,1,8,6,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32c94940949c4a4c44f24418820c2),(1,p 0xca64a5034b1c318818c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step48914 : Forces 13 101 9 [4,7,0,0,0,1,0,6,8,0,3,2] [] Required := by
  refine priced 10003 [(233,p 0x32629231482a51cc4cf34618830c2),(697,p 0x32629231482649cc44d34418820c2),(233,p 0x32529229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step48915 : Forces 13 101 9 [4,7,0,0,0,1,0,6,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step21492 : Forces 13 101 8 [4,7,0,0,0,1,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step48909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48910⟩, step48911⟩, step48912⟩, True.intro⟩, step48913⟩, True.intro⟩, step48914⟩, step48915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21493 : Forces 13 101 8 [4,0,7,0,0,1,0,6,0,0,3,2] [] Required := by
  refine priced 10001 [(323,p 0x65931282649cc44f18831a3082),(537,p 0x65931282649cc44d1883122082),(645,p 0x65325282241cc34910830e1882),(108,p 0x1925291e39cc34910830e1882)] ?_
  decide +kernel

theorem step21494 : Forces 13 101 8 [4,0,0,7,0,1,0,6,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x65931282649cc4472906922082),(1,p 0x65525282241cc3462904921882)] ?_
  decide +kernel

theorem step21495 : Forces 13 101 8 [4,0,0,0,7,1,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x65931282649cc24e51e69a2082),(166,p 0x65931282649cc20e51a6922082),(334,p 0x65525282241cc20e51a48e1882),(583,p 0xb52838a1082),(83,p 0xe1084)] ?_
  decide +kernel

theorem step21496 : Forces 13 101 8 [4,0,0,0,0,1,7,6,0,0,3,2] [] Required := by
  refine priced 9997 [(149,p 0x659312818938c4989a689e3082),(597,p 0x659292812938949889a4922082),(75,p 0x653252812938949879648e1882),(1045,p 0x194c94a069638e1882),(74,p 0x194c94a069238e1882)] ?_
  decide +kernel

theorem step21497 : Forces 13 101 8 [4,0,0,0,0,1,0,6,7,0,3,2] [] Required := by
  refine priced 9997 [(238,p 0x64c524629064c3989a269a3082),(119,p 0x64c52462904c939899e69a3082),(595,p 0x64c52462904c939889a6922082),(953,p 0xe1084)] ?_
  decide +kernel

theorem step21498 : Forces 13 101 8 [4,0,0,0,0,1,0,6,0,7,3,2] [] Required := by
  refine priced 16 [(1,p 0x3262504c939889a6922082),(2,p 0x2a4a5044839869a48e1882)] ?_
  decide +kernel

theorem step10114 : Forces 13 101 7 [4,0,0,0,0,1,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step21491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21492⟩, step21493⟩, step21494⟩, step21495⟩, True.intro⟩, step21496⟩, True.intro⟩, step21497⟩, step21498⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
