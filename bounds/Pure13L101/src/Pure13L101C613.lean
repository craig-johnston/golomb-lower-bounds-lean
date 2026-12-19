import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30082 : Forces 13 101 9 [1,0,0,0,5,0,3,0,0,7,2,4] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step30083 : Forces 13 101 9 [1,8,0,0,5,0,3,0,0,7,2,4] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step30084 : Forces 13 101 9 [1,0,8,0,5,0,3,0,0,7,2,4] [] Required := by
  refine priced 16 [(1,p 0x1964c41c890628f1883162882),(1,p 0x1744841c78e628b10830e1882),(1,p 0x4d121071e318a14840e1882)] ?_
  decide +kernel

theorem step30085 : Forces 13 101 9 [1,0,0,8,5,0,3,0,0,7,2,4] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step30086 : Forces 13 101 9 [1,0,0,0,5,8,3,0,0,7,2,4] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step30087 : Forces 13 101 9 [1,0,0,0,5,0,3,8,0,7,2,4] [] Required := by
  refine priced 10000 [(238,p 0x19312818939324c5226962882),(476,p 0x19312818939120c51e6962882),(715,p 0x12948f18c51638e1882),(238,p 0x12948f18c51638a1082),(476,p 0x38a1082)] ?_
  decide +kernel

theorem step30088 : Forces 13 101 9 [1,0,0,0,5,0,3,0,8,7,2,4] [] Required := by
  refine priced 10000 [(357,p 0xc9883911cc51e5962882),(714,p 0x992838f1cc51e58e1882),(1072,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step13834 : Forces 13 101 8 [1,0,0,0,5,0,3,0,0,7,2,4] [] Required := by
  refine splitGap ?_ step30082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30083⟩, step30084⟩, step30085⟩, True.intro⟩, step30086⟩, True.intro⟩, step30087⟩, step30088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13835 : Forces 13 101 8 [1,0,0,0,0,5,3,0,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92838941889e5962882),(1,p 0xcb2992838841879a4922082),(1,p 0x6534c841c69638e1882)] ?_
  decide +kernel

theorem step13836 : Forces 13 101 8 [1,7,0,0,0,5,3,0,0,0,2,4] [] Required := by
  refine collision 0 2 5 7 8 ?_
  decide +kernel

theorem step13837 : Forces 13 101 8 [1,0,7,0,0,5,3,0,0,0,2,4] [] Required := by
  refine priced 10002 [(625,p 0x6594c941c4a0c44f1483122082),(313,p 0x6594c941c4a0c3cd1083122082),(312,p 0x6594c941c420c3cd1083122082),(313,p 0x6574c841c420c3c910830e1882),(312,p 0x65344841c420c3c910830e1882)] ?_
  decide +kernel

theorem step13838 : Forces 13 101 8 [1,0,0,7,0,5,3,0,0,0,2,4] [] Required := by
  refine priced 10000 [(75,p 0x65964c41c620c4c829089e3882),(978,p 0x6594c941c4a0c3c72904922082),(263,p 0x6574c941c420c3c72904922082),(263,p 0x194d1210710830629448e1882),(301,p 0xca6890838629438a1082)] ?_
  decide +kernel

theorem step13839 : Forces 13 101 8 [1,0,0,0,7,5,3,0,0,0,2,4] [] Required := by
  refine priced 9999 [(222,p 0x6594c941c420c21051e6922082),(1111,p 0x6594c941c420c21051e58e1882),(667,p 0x194d321071638e1882),(667,p 0x94a438a1082)] ?_
  decide +kernel

theorem step13840 : Forces 13 101 8 [1,0,0,0,0,5,3,7,0,0,2,4] [] Required := by
  refine priced 10002 [(34,p 0x659312818938c498ba679a3082),(444,p 0x659312818938c4989a679a3082),(34,p 0x659312818938c4989a24922082),(751,p 0x6494a469248e1882),(580,p 0x1238a1082)] ?_
  decide +kernel

theorem step13841 : Forces 13 101 8 [1,0,0,0,0,5,3,0,7,0,2,4] [] Required := by
  refine priced 10002 [(417,p 0x64c524992838941879e5922082),(833,p 0x64c524992838941879a4922082),(417,p 0x64c524992838941879a48e1882),(416,p 0x629438a1082)] ?_
  decide +kernel

theorem step13842 : Forces 13 101 8 [1,0,0,0,0,5,3,0,0,7,2,4] [] Required := by
  refine priced 10006 [(221,p 0x32c98838c4189a279a3082),(367,p 0x32990838841879648e1882),(1250,p 0x2e890838841879248e1882),(74,p 0x26890838841869238a1082),(514,p 0x4c842069238a1082),(74,p 0x4c842059238a1082)] ?_
  decide +kernel

theorem step6620 : Forces 13 101 7 [1,0,0,0,0,5,3,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step13835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13836⟩, step13837⟩, step13838⟩, step13839⟩, True.intro⟩, True.intro⟩, step13840⟩, step13841⟩, step13842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2693 : Forces 13 101 6 [1,0,0,0,0,5,3,0,0,0,2,4] [] Required := by
  refine advance 10 12 ?_ step6620
  decide +kernel

theorem step13843 : Forces 13 101 8 [1,0,0,0,0,0,3,5,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2625025272689e5962882),(1,p 0xcb24a5025272279a4922082),(1,p 0x65325281e69638e1882)] ?_
  decide +kernel

theorem step13844 : Forces 13 101 8 [1,7,0,0,0,0,3,5,0,0,2,4] [] Required := by
  refine collision 0 2 6 8 8 ?_
  decide +kernel

theorem step13845 : Forces 13 101 8 [1,0,7,0,0,0,3,5,0,0,2,4] [] Required := by
  refine priced 10000 [(571,p 0x65931281893934511883162882),(96,p 0x65325281293913cb1483122082),(666,p 0x653252812939134b10830e1882),(286,p 0xc92948f2c910830e1882),(381,p 0x14a50a1082),(143,p 0xa1082)] ?_
  decide +kernel

theorem step13846 : Forces 13 101 8 [1,0,0,7,0,0,3,5,0,0,2,4] [] Required := by
  refine priced 10000 [(648,p 0x65931281893934482906962882),(185,p 0x65325281293913c52904922082),(93,p 0x3299294113452904922082),(278,p 0x32992941134529048e1882),(92,p 0x3299294112c529048e1882),(93,p 0xc92948f2c529048e1882)] ?_
  decide +kernel

theorem step13847 : Forces 13 101 8 [1,0,0,0,7,0,3,5,0,0,2,4] [] Required := by
  refine priced 10003 [(259,p 0x659312818939324c5227962882),(172,p 0x659312818939320c5227962882),(259,p 0x659312818939320c5226962882),(258,p 0x65325281293911cc51648e1882),(431,p 0x5a9418c61238a1082),(87,p 0x294a1238a1082),(1120,p 0x38a1082),(86,p 0xa1082)] ?_
  decide +kernel

theorem step13848 : Forces 13 101 8 [1,0,0,0,0,7,3,5,0,0,2,4] [] Required := by
  refine priced 10002 [(34,p 0x659312818938c498ba679a3082),(444,p 0x659312818938c4989a679a3082),(34,p 0x659312818938c4989a24922082),(751,p 0x6494a469248e1882),(580,p 0x1238a1082)] ?_
  decide +kernel

theorem step13849 : Forces 13 101 8 [1,0,0,0,0,0,3,5,7,0,2,4] [] Required := by
  refine priced 10001 [(206,p 0x64c524629031472699e5962882),(103,p 0x64c52462902d472689e5962882),(413,p 0x32629231482689e5962882),(206,p 0x32629231482689e5922082),(103,p 0x3262922d482689a5922082),(206,p 0x2259248e1882)] ?_
  decide +kernel

theorem step13850 : Forces 13 101 8 [1,0,0,0,0,0,3,5,0,7,2,4] [] Required := by
  refine priced 10001 [(179,p 0x3262503127329a27962882),(535,p 0x32625031272689e5962882),(774,p 0x2259238a1082),(1369,p 0x59238a1082)] ?_
  decide +kernel

theorem step6621 : Forces 13 101 7 [1,0,0,0,0,0,3,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step13843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13844⟩, step13845⟩, step13846⟩, step13847⟩, step13848⟩, True.intro⟩, True.intro⟩, step13849⟩, step13850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2694 : Forces 13 101 6 [1,0,0,0,0,0,3,5,0,0,2,4] [] Required := by
  refine advance 10 12 ?_ step6621
  decide +kernel

theorem step13851 : Forces 13 101 8 [1,0,0,0,0,0,3,0,5,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xc98a49925072689e5962882),(1,p 0xc98a49325072279a4922082),(1,p 0x18a51321071e69638e1882)] ?_
  decide +kernel

theorem step63810 : Forces 13 101 10 [1,7,0,0,0,0,3,0,5,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step117768 : Forces 13 101 11 [1,7,9,0,0,0,3,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step187790 : Forces 13 101 12 [1,7,9,10,0,0,3,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step275761 : Forces 13 101 13 [1,7,9,10,11,0,3,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step275762 : Forces 13 101 13 [1,7,9,10,11,12,3,0,5,0,2,4] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step275763 : Forces 13 101 13 [1,7,9,10,11,0,3,12,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step275764 : Forces 13 101 13 [1,7,9,10,11,0,3,0,5,12,2,4] [] Required := by
  refine collision 2 4 8 11 19 ?_
  decide +kernel

theorem step187791 : Forces 13 101 12 [1,7,9,10,11,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275762⟩, True.intro⟩, step275763⟩, True.intro⟩, step275764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187792 : Forces 13 101 12 [1,7,9,10,0,11,3,0,5,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step187793 : Forces 13 101 12 [1,7,9,10,0,0,3,11,5,0,2,4] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step187794 : Forces 13 101 12 [1,7,9,10,0,0,3,0,5,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117769 : Forces 13 101 11 [1,7,9,10,0,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187791⟩, step187792⟩, True.intro⟩, step187793⟩, True.intro⟩, step187794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187795 : Forces 13 101 12 [1,7,9,0,10,0,3,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step275765 : Forces 13 101 13 [1,7,9,11,10,0,3,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step361360 : Forces 13 101 14 [1,7,9,11,10,12,3,0,5,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step361361 : Forces 13 101 14 [1,7,9,11,10,12,3,13,5,0,2,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step361362 : Forces 13 101 14 [1,7,9,11,10,12,3,0,5,13,2,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step275766 : Forces 13 101 13 [1,7,9,11,10,12,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step361360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361361⟩, True.intro⟩, step361362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275767 : Forces 13 101 13 [1,7,9,11,10,0,3,12,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step275768 : Forces 13 101 13 [1,7,9,11,10,0,3,0,5,12,2,4] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step187796 : Forces 13 101 12 [1,7,9,11,10,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275766⟩, True.intro⟩, step275767⟩, True.intro⟩, step275768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275769 : Forces 13 101 13 [1,7,9,0,10,11,3,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275770 : Forces 13 101 13 [1,7,9,12,10,11,3,0,5,0,2,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step275771 : Forces 13 101 13 [1,7,9,0,10,11,3,12,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step275772 : Forces 13 101 13 [1,7,9,0,10,11,3,0,5,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step187797 : Forces 13 101 12 [1,7,9,0,10,11,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275771⟩, True.intro⟩, step275772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187798 : Forces 13 101 12 [1,7,9,0,10,0,3,11,5,0,2,4] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step187799 : Forces 13 101 12 [1,7,9,0,10,0,3,0,5,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117770 : Forces 13 101 11 [1,7,9,0,10,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187796⟩, True.intro⟩, step187797⟩, True.intro⟩, step187798⟩, True.intro⟩, step187799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187800 : Forces 13 101 12 [1,7,9,0,0,10,3,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step187801 : Forces 13 101 12 [1,7,9,11,0,10,3,0,5,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step275773 : Forces 13 101 13 [1,7,9,0,11,10,3,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275774 : Forces 13 101 13 [1,7,9,12,11,10,3,0,5,0,2,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step275775 : Forces 13 101 13 [1,7,9,0,11,10,3,12,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step275776 : Forces 13 101 13 [1,7,9,0,11,10,3,0,5,12,2,4] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step187802 : Forces 13 101 12 [1,7,9,0,11,10,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275775⟩, True.intro⟩, step275776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187803 : Forces 13 101 12 [1,7,9,0,0,10,3,11,5,0,2,4] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step187804 : Forces 13 101 12 [1,7,9,0,0,10,3,0,5,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117771 : Forces 13 101 11 [1,7,9,0,0,10,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187801⟩, step187802⟩, True.intro⟩, True.intro⟩, step187803⟩, True.intro⟩, step187804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117772 : Forces 13 101 11 [1,7,9,0,0,0,3,10,5,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c9a678a41852082902),(834,p 0x7962108)] ?_
  decide +kernel

theorem step117773 : Forces 13 101 11 [1,7,9,0,0,0,3,0,5,10,2,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step63811 : Forces 13 101 10 [1,7,9,0,0,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step117768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117769⟩, step117770⟩, step117771⟩, True.intro⟩, step117772⟩, True.intro⟩, step117773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117774 : Forces 13 101 11 [1,7,0,9,0,0,3,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step187805 : Forces 13 101 12 [1,7,10,9,0,0,3,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step275777 : Forces 13 101 13 [1,7,10,9,11,0,3,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step275778 : Forces 13 101 13 [1,7,10,9,11,12,3,0,5,0,2,4] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step275779 : Forces 13 101 13 [1,7,10,9,11,0,3,12,5,0,2,4] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step275780 : Forces 13 101 13 [1,7,10,9,11,0,3,0,5,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step187806 : Forces 13 101 12 [1,7,10,9,11,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275778⟩, True.intro⟩, step275779⟩, True.intro⟩, step275780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187807 : Forces 13 101 12 [1,7,10,9,0,11,3,0,5,0,2,4] [] Required := by
  refine priced 10002 [(1111,p 0x3262924c941c4a0c3c72902946),(556,p 0x193149264a0e25061e2948)] ?_
  decide +kernel

theorem step187808 : Forces 13 101 12 [1,7,10,9,0,0,3,11,5,0,2,4] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step187809 : Forces 13 101 12 [1,7,10,9,0,0,3,0,5,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117775 : Forces 13 101 11 [1,7,10,9,0,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187806⟩, step187807⟩, True.intro⟩, step187808⟩, True.intro⟩, step187809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187810 : Forces 13 101 12 [1,7,0,9,10,0,3,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step187811 : Forces 13 101 12 [1,7,11,9,10,0,3,0,5,0,2,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step275781 : Forces 13 101 13 [1,7,0,9,10,11,3,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step275782 : Forces 13 101 13 [1,7,12,9,10,11,3,0,5,0,2,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step275783 : Forces 13 101 13 [1,7,0,9,10,11,3,12,5,0,2,4] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e2c518828c2),(741,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step275784 : Forces 13 101 13 [1,7,0,9,10,11,3,0,5,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step187812 : Forces 13 101 12 [1,7,0,9,10,11,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275783⟩, True.intro⟩, step275784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187813 : Forces 13 101 12 [1,7,0,9,10,0,3,11,5,0,2,4] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step187814 : Forces 13 101 12 [1,7,0,9,10,0,3,0,5,11,2,4] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a24318818c2)] ?_
  decide +kernel

theorem step117776 : Forces 13 101 11 [1,7,0,9,10,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187811⟩, True.intro⟩, True.intro⟩, step187812⟩, True.intro⟩, step187813⟩, True.intro⟩, step187814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187815 : Forces 13 101 12 [1,7,0,9,0,10,3,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step187816 : Forces 13 101 12 [1,7,11,9,0,10,3,0,5,0,2,4] [] Required := by
  refine priced 10002 [(1111,p 0x3262924c941c4a0c3c72902946),(556,p 0x193149264a0e25061e2948)] ?_
  decide +kernel

theorem step275785 : Forces 13 101 13 [1,7,0,9,11,10,3,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step275786 : Forces 13 101 13 [1,7,12,9,11,10,3,0,5,0,2,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step275787 : Forces 13 101 13 [1,7,0,9,11,10,3,12,5,0,2,4] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step275788 : Forces 13 101 13 [1,7,0,9,11,10,3,0,5,12,2,4] [] Required := by
  refine priced 10002 [(833,p 0x5c941c420c24418820c2),(834,p 0x4c941c420c24418820c2)] ?_
  decide +kernel

theorem step187817 : Forces 13 101 12 [1,7,0,9,11,10,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275787⟩, True.intro⟩, step275788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187818 : Forces 13 101 12 [1,7,0,9,0,10,3,11,5,0,2,4] [] Required := by
  refine priced 9998 [(385,p 0x3262922d482239482c418820c2),(384,p 0x1931491e39482c418820c2),(385,p 0x1931491e394824418820c2),(384,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step187819 : Forces 13 101 12 [1,7,0,9,0,10,3,0,5,11,2,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step117777 : Forces 13 101 11 [1,7,0,9,0,10,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187816⟩, True.intro⟩, step187817⟩, True.intro⟩, True.intro⟩, step187818⟩, True.intro⟩, step187819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117778 : Forces 13 101 11 [1,7,0,9,0,0,3,10,5,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c9a639482c518828c2),(834,p 0x3c529418c6)] ?_
  decide +kernel

theorem step117779 : Forces 13 101 11 [1,7,0,9,0,0,3,0,5,10,2,4] [] Required := by
  refine priced 10002 [(278,p 0x64c41c9a239482c518828c2),(833,p 0x54941c89e39482c418820c2),(278,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step63812 : Forces 13 101 10 [1,7,0,9,0,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step117774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117775⟩, True.intro⟩, step117776⟩, step117777⟩, True.intro⟩, step117778⟩, True.intro⟩, step117779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117780 : Forces 13 101 11 [1,7,0,0,9,0,3,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step187820 : Forces 13 101 12 [1,7,10,0,9,0,3,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step275789 : Forces 13 101 13 [1,7,10,11,9,0,3,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step275790 : Forces 13 101 13 [1,7,10,11,9,12,3,0,5,0,2,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step275791 : Forces 13 101 13 [1,7,10,11,9,0,3,12,5,0,2,4] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step275792 : Forces 13 101 13 [1,7,10,11,9,0,3,0,5,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step187821 : Forces 13 101 12 [1,7,10,11,9,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275790⟩, True.intro⟩, step275791⟩, True.intro⟩, step275792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275793 : Forces 13 101 13 [1,7,10,0,9,11,3,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step361363 : Forces 13 101 14 [1,7,10,12,9,11,3,0,5,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step361364 : Forces 13 101 14 [1,7,10,12,9,11,3,13,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step361365 : Forces 13 101 14 [1,7,10,12,9,11,3,0,5,13,2,4] [] Required := by
  refine collision 4 6 8 11 20 ?_
  decide +kernel

theorem step275794 : Forces 13 101 13 [1,7,10,12,9,11,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step361363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361364⟩, True.intro⟩, step361365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275795 : Forces 13 101 13 [1,7,10,0,9,11,3,12,5,0,2,4] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step275796 : Forces 13 101 13 [1,7,10,0,9,11,3,0,5,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step187822 : Forces 13 101 12 [1,7,10,0,9,11,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275795⟩, True.intro⟩, step275796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187823 : Forces 13 101 12 [1,7,10,0,9,0,3,11,5,0,2,4] [] Required := by
  refine priced 9996 [(104,p 0xc98a48c520628e4c931499041872083902),(729,p 0xc98a48c520628e4c931478c41852082902)] ?_
  decide +kernel

theorem step187824 : Forces 13 101 12 [1,7,10,0,9,0,3,0,5,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117781 : Forces 13 101 11 [1,7,10,0,9,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187821⟩, True.intro⟩, step187822⟩, True.intro⟩, step187823⟩, True.intro⟩, step187824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187825 : Forces 13 101 12 [1,7,0,10,9,0,3,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step187826 : Forces 13 101 12 [1,7,11,10,9,0,3,0,5,0,2,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step275797 : Forces 13 101 13 [1,7,0,10,9,11,3,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step275798 : Forces 13 101 13 [1,7,12,10,9,11,3,0,5,0,2,4] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step275799 : Forces 13 101 13 [1,7,0,10,9,11,3,12,5,0,2,4] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step275800 : Forces 13 101 13 [1,7,0,10,9,11,3,0,5,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step187827 : Forces 13 101 12 [1,7,0,10,9,11,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275799⟩, True.intro⟩, step275800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187828 : Forces 13 101 12 [1,7,0,10,9,0,3,11,5,0,2,4] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step187829 : Forces 13 101 12 [1,7,0,10,9,0,3,0,5,11,2,4] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step117782 : Forces 13 101 11 [1,7,0,10,9,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187826⟩, True.intro⟩, True.intro⟩, step187827⟩, True.intro⟩, step187828⟩, True.intro⟩, step187829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187830 : Forces 13 101 12 [1,7,0,0,9,10,3,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step187831 : Forces 13 101 12 [1,7,11,0,9,10,3,0,5,0,2,4] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step275801 : Forces 13 101 13 [1,7,0,11,9,10,3,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step275802 : Forces 13 101 13 [1,7,12,11,9,10,3,0,5,0,2,4] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step275803 : Forces 13 101 13 [1,7,0,11,9,10,3,12,5,0,2,4] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step275804 : Forces 13 101 13 [1,7,0,11,9,10,3,0,5,12,2,4] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step187832 : Forces 13 101 12 [1,7,0,11,9,10,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275803⟩, True.intro⟩, step275804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187833 : Forces 13 101 12 [1,7,0,0,9,10,3,11,5,0,2,4] [] Required := by
  refine collision 4 6 6 9 19 ?_
  decide +kernel

theorem step187834 : Forces 13 101 12 [1,7,0,0,9,10,3,0,5,11,2,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step117783 : Forces 13 101 11 [1,7,0,0,9,10,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187831⟩, step187832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187833⟩, True.intro⟩, step187834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117784 : Forces 13 101 11 [1,7,0,0,9,0,3,10,5,0,2,4] [] Required := by
  refine priced 33 [(2,p 0x19314918a40c51c992628f34518828c2),(1,p 0xc98a48c520992628f34518828c2)] ?_
  decide +kernel

theorem step117785 : Forces 13 101 11 [1,7,0,0,9,0,3,0,5,10,2,4] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step63813 : Forces 13 101 10 [1,7,0,0,9,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step117780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117781⟩, step117782⟩, True.intro⟩, step117783⟩, True.intro⟩, step117784⟩, True.intro⟩, step117785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117786 : Forces 13 101 11 [1,7,0,0,0,9,3,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step187835 : Forces 13 101 12 [1,7,10,0,0,9,3,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step187836 : Forces 13 101 12 [1,7,10,11,0,9,3,0,5,0,2,4] [] Required := by
  refine priced 10002 [(1111,p 0x3262924c941c4a0c3c72902946),(556,p 0x193149264a0e25061e2948)] ?_
  decide +kernel

theorem step361366 : Forces 13 101 14 [1,7,10,0,11,9,3,0,5,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step361367 : Forces 13 101 14 [1,7,10,13,11,9,3,0,5,0,2,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step361368 : Forces 13 101 14 [1,7,10,0,11,9,3,13,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step361369 : Forces 13 101 14 [1,7,10,0,11,9,3,0,5,13,2,4] [] Required := by
  refine collision 4 6 8 11 20 ?_
  decide +kernel

theorem step275805 : Forces 13 101 13 [1,7,10,0,11,9,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step361366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361368⟩, True.intro⟩, step361369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187837 : Forces 13 101 12 [1,7,10,0,11,9,3,0,5,0,2,4] [] Required := by
  refine advance 5 7 ?_ step275805
  decide +kernel

theorem step187838 : Forces 13 101 12 [1,7,10,0,0,9,3,11,5,0,2,4] [] Required := by
  refine priced 10002 [(1667,p 0x1931491e68841842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step187839 : Forces 13 101 12 [1,7,10,0,0,9,3,0,5,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117787 : Forces 13 101 11 [1,7,10,0,0,9,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187836⟩, step187837⟩, True.intro⟩, True.intro⟩, step187838⟩, True.intro⟩, step187839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117788 : Forces 13 101 11 [1,7,0,10,0,9,3,0,5,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step187840 : Forces 13 101 12 [1,7,0,0,10,9,3,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step187841 : Forces 13 101 12 [1,7,11,0,10,9,3,0,5,0,2,4] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step361370 : Forces 13 101 14 [1,7,0,11,10,9,3,0,5,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step361371 : Forces 13 101 14 [1,7,13,11,10,9,3,0,5,0,2,4] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step361372 : Forces 13 101 14 [1,7,0,11,10,9,3,13,5,0,2,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step361373 : Forces 13 101 14 [1,7,0,11,10,9,3,0,5,13,2,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step275806 : Forces 13 101 13 [1,7,0,11,10,9,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step361370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361372⟩, True.intro⟩, step361373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187842 : Forces 13 101 12 [1,7,0,11,10,9,3,0,5,0,2,4] [] Required := by
  refine advance 5 7 ?_ step275806
  decide +kernel

theorem step187843 : Forces 13 101 12 [1,7,0,0,10,9,3,11,5,0,2,4] [] Required := by
  refine collision 4 6 6 9 19 ?_
  decide +kernel

theorem step187844 : Forces 13 101 12 [1,7,0,0,10,9,3,0,5,11,2,4] [] Required := by
  refine collision 4 7 8 12 22 ?_
  decide +kernel

theorem step117789 : Forces 13 101 11 [1,7,0,0,10,9,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187841⟩, step187842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187843⟩, True.intro⟩, step187844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117790 : Forces 13 101 11 [1,7,0,0,0,9,3,10,5,0,2,4] [] Required := by
  refine priced 10003 [(278,p 0x19314918a40c51c628c4d33c618830c2),(278,p 0x64c52462904cf2c418820c2),(555,p 0x3262923cd24418820c2)] ?_
  decide +kernel

theorem step117791 : Forces 13 101 11 [1,7,0,0,0,9,3,0,5,10,2,4] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step63814 : Forces 13 101 10 [1,7,0,0,0,9,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step117786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117787⟩, step117788⟩, step117789⟩, True.intro⟩, True.intro⟩, step117790⟩, True.intro⟩, step117791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63815 : Forces 13 101 10 [1,7,0,0,0,0,3,9,5,0,2,4] [] Required := by
  refine priced 10001 [(741,p 0x326292314816a3934cf2c518828c2),(370,p 0xc96a4913cb24418820c2),(370,p 0xf2c91c318818c2)] ?_
  decide +kernel

theorem step63816 : Forces 13 101 10 [1,7,0,0,0,0,3,0,5,9,2,4] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step30089 : Forces 13 101 9 [1,7,0,0,0,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step63810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63811⟩, step63812⟩, step63813⟩, step63814⟩, True.intro⟩, step63815⟩, True.intro⟩, step63816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13852 : Forces 13 101 8 [1,7,0,0,0,0,3,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step30089
  decide +kernel

theorem step30090 : Forces 13 101 9 [1,0,7,0,0,0,3,0,5,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step117792 : Forces 13 101 11 [1,8,7,0,0,0,3,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step117793 : Forces 13 101 11 [1,8,7,10,0,0,3,0,5,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step187845 : Forces 13 101 12 [1,8,7,0,10,0,3,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187846 : Forces 13 101 12 [1,8,7,11,10,0,3,0,5,0,2,4] [] Required := by
  refine priced 5 [(1,p 0xc96a493250722398a)] ?_
  decide +kernel

theorem step275807 : Forces 13 101 13 [1,8,7,0,10,11,3,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275808 : Forces 13 101 13 [1,8,7,12,10,11,3,0,5,0,2,4] [] Required := by
  refine priced 10002 [(417,p 0x64c5249928389418420a),(1250,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step275809 : Forces 13 101 13 [1,8,7,0,10,11,3,12,5,0,2,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step275810 : Forces 13 101 13 [1,8,7,0,10,11,3,0,5,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step187847 : Forces 13 101 12 [1,8,7,0,10,11,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275809⟩, True.intro⟩, step275810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187848 : Forces 13 101 12 [1,8,7,0,10,0,3,11,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step187849 : Forces 13 101 12 [1,8,7,0,10,0,3,0,5,11,2,4] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step117794 : Forces 13 101 11 [1,8,7,0,10,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187846⟩, True.intro⟩, step187847⟩, True.intro⟩, step187848⟩, True.intro⟩, step187849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117795 : Forces 13 101 11 [1,8,7,0,0,10,3,0,5,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e58a41842082102)] ?_
  decide +kernel

theorem step117796 : Forces 13 101 11 [1,8,7,0,0,0,3,10,5,0,2,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step117797 : Forces 13 101 11 [1,8,7,0,0,0,3,0,5,10,2,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step63817 : Forces 13 101 10 [1,8,7,0,0,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step117792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117793⟩, step117794⟩, step117795⟩, True.intro⟩, step117796⟩, True.intro⟩, step117797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30091 : Forces 13 101 9 [1,8,7,0,0,0,3,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63817
  decide +kernel

theorem step30092 : Forces 13 101 9 [1,0,7,8,0,0,3,0,5,0,2,4] [] Required := by
  refine priced 9996 [(312,p 0x32629264b41c9a239481ca3162882),(313,p 0x3262924c941c89e314814a3122082),(625,p 0x325a924c941c89e294814a3122082),(312,p 0x192d49264a0e44f14a4122082)] ?_
  decide +kernel

theorem step63818 : Forces 13 101 10 [1,0,7,0,8,0,3,0,5,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step187850 : Forces 13 101 12 [1,9,7,0,8,0,3,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187851 : Forces 13 101 12 [1,9,7,11,8,0,3,0,5,0,2,4] [] Required := by
  refine priced 40 [(2,p 0x32629264b41c99262873103986),(2,p 0x193149264a0e4473143188),(1,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step275811 : Forces 13 101 13 [1,9,7,0,8,11,3,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275812 : Forces 13 101 13 [1,9,7,12,8,11,3,0,5,0,2,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step275813 : Forces 13 101 13 [1,9,7,0,8,11,3,12,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step275814 : Forces 13 101 13 [1,9,7,0,8,11,3,0,5,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step187852 : Forces 13 101 12 [1,9,7,0,8,11,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275813⟩, True.intro⟩, step275814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187853 : Forces 13 101 12 [1,9,7,0,8,0,3,11,5,0,2,4] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step187854 : Forces 13 101 12 [1,9,7,0,8,0,3,0,5,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117798 : Forces 13 101 11 [1,9,7,0,8,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187851⟩, True.intro⟩, step187852⟩, True.intro⟩, step187853⟩, True.intro⟩, step187854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63819 : Forces 13 101 10 [1,9,7,0,8,0,3,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117798
  decide +kernel

theorem step63820 : Forces 13 101 10 [1,0,7,9,8,0,3,0,5,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step63821 : Forces 13 101 10 [1,0,7,0,8,9,3,0,5,0,2,4] [] Required := by
  refine priced 10002 [(313,p 0x193149325a0e250612828f1c83162882),(468,p 0xc98a493250712830f1483122082),(625,p 0xc98a493250710830b14830e1882)] ?_
  decide +kernel

theorem step63822 : Forces 13 101 10 [1,0,7,0,8,0,3,9,5,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63823 : Forces 13 101 10 [1,0,7,0,8,0,3,0,5,9,2,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30093 : Forces 13 101 9 [1,0,7,0,8,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step63818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63819⟩, True.intro⟩, step63820⟩, True.intro⟩, step63821⟩, True.intro⟩, step63822⟩, True.intro⟩, step63823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30094 : Forces 13 101 9 [1,0,7,0,0,8,3,0,5,0,2,4] [] Required := by
  refine priced 10001 [(111,p 0x3262924c941c4a0c44f1883122082),(889,p 0x3262924c941c4a0c3cd1483122082),(111,p 0x3262924c941c420c3cd1483122082),(667,p 0x325a924c941c420c3cb10830e1882),(333,p 0x14a50a1082)] ?_
  decide +kernel

theorem step30095 : Forces 13 101 9 [1,0,7,0,0,0,3,8,5,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0x326292314818a3934cd1883162882),(834,p 0xf2c910830e1882)] ?_
  decide +kernel

theorem step30096 : Forces 13 101 9 [1,0,7,0,0,0,3,0,5,8,2,4] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step13853 : Forces 13 101 8 [1,0,7,0,0,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step30090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30091⟩, True.intro⟩, step30092⟩, step30093⟩, step30094⟩, True.intro⟩, step30095⟩, True.intro⟩, step30096⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
