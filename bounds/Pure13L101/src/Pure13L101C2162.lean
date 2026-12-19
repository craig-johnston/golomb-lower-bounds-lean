import Pure13L101C0
import Pure13L101C1
import Pure13L101C210
import Pure13L101C228
import Pure13L101C232
import Pure13L101C233
import Pure13L101C252
import Pure13L101C255
import Pure13L101C256
import Pure13L101C257
import Pure13L101C258
import Pure13L101C264
import Pure13L101C269
import Pure13L101C270
import Pure13L101C271
import Pure13L101C462
import Pure13L101C467
import Pure13L101C486
import Pure13L101C491
import Pure13L101C492
import Pure13L101C493
import Pure13L101C494
import Pure13L101C497
import Pure13L101C506
import Pure13L101C517
import Pure13L101C539
import Pure13L101C573
import Pure13L101C574
import Pure13L101C580
import Pure13L101C581
import Pure13L101C582
import Pure13L101C586
import Pure13L101C588
import Pure13L101C589
import Pure13L101C596
import Pure13L101C598
import Pure13L101C599
import Pure13L101C606
import Pure13L101C608
import Pure13L101C614
import Pure13L101C615
import Pure13L101C616
import Pure13L101C621
import Pure13L101C622
import Pure13L101C623
import Pure13L101C641
import Pure13L101C646
import Pure13L101C647
import Pure13L101C660
import Pure13L101C670
import Pure13L101C684
import Pure13L101C709
import Pure13L101C734
import Pure13L101C756
import Pure13L101C777
import Pure13L101C808
import Pure13L101C869
import Pure13L101C930
import Pure13L101C931
import Pure13L101C985
import Pure13L101C1020
import Pure13L101C1066
import Pure13L101C1084
import Pure13L101C1121
import Pure13L101C1122
import Pure13L101C1149
import Pure13L101C1151
import Pure13L101C1156
import Pure13L101C1157
import Pure13L101C1158
import Pure13L101C1159
import Pure13L101C1193
import Pure13L101C1194
import Pure13L101C1229
import Pure13L101C1231
import Pure13L101C1267
import Pure13L101C1268
import Pure13L101C1297
import Pure13L101C1300
import Pure13L101C1301
import Pure13L101C1302
import Pure13L101C1310
import Pure13L101C1312
import Pure13L101C1315
import Pure13L101C1342
import Pure13L101C1353
import Pure13L101C1388
import Pure13L101C1390
import Pure13L101C1410
import Pure13L101C1422
import Pure13L101C1470
import Pure13L101C1525
import Pure13L101C1526
import Pure13L101C1546
import Pure13L101C1554
import Pure13L101C1575
import Pure13L101C1606
import Pure13L101C1641
import Pure13L101C1672
import Pure13L101C1703
import Pure13L101C1704
import Pure13L101C1731
import Pure13L101C1732
import Pure13L101C1733
import Pure13L101C1734
import Pure13L101C1859
import Pure13L101C1860
import Pure13L101C1861
import Pure13L101C1896
import Pure13L101C1994
import Pure13L101C2029
import Pure13L101C2034
import Pure13L101C2040
import Pure13L101C2049
import Pure13L101C2057
import Pure13L101C2065
import Pure13L101C2066
import Pure13L101C2071
import Pure13L101C2076
import Pure13L101C2077
import Pure13L101C2085
import Pure13L101C2088
import Pure13L101C2093
import Pure13L101C2095
import Pure13L101C2096
import Pure13L101C2098
import Pure13L101C2099
import Pure13L101C2100
import Pure13L101C2101
import Pure13L101C2107
import Pure13L101C2113
import Pure13L101C2114
import Pure13L101C2117
import Pure13L101C2120
import Pure13L101C2121
import Pure13L101C2122
import Pure13L101C2135
import Pure13L101C2140
import Pure13L101C2141
import Pure13L101C2145
import Pure13L101C2148
import Pure13L101C2149
import Pure13L101C2150
import Pure13L101C2159
import Pure13L101C2160
import Pure13L101C2161

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step80 : Forces 13 101 4 [1,2,0,0,0,0,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380⟩, step381⟩, step382⟩, step383⟩, step384⟩, step385⟩, step386⟩, step387⟩, step388⟩, step389⟩
  decide +kernel

theorem step10 : Forces 13 101 3 [1,0,2,0,0,0,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step81 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82⟩, True.intro⟩, step83⟩, step84⟩, step85⟩, step86⟩, step87⟩, step88⟩, step89⟩, step90⟩, step91⟩
  decide +kernel

theorem step480 : Forces 13 101 5 [1,0,0,2,0,0,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step1666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1667⟩, step1668⟩, True.intro⟩, step1669⟩, step1670⟩, step1671⟩, step1672⟩, step1673⟩, step1674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step490 : Forces 13 101 5 [1,0,0,2,0,0,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step1712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1713⟩, step1714⟩, True.intro⟩, step1715⟩, step1716⟩, step1717⟩, step1718⟩, step1719⟩, step1720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step541 : Forces 13 101 5 [1,0,0,0,2,0,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step1804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1805⟩, step1806⟩, step1807⟩, True.intro⟩, step1808⟩, step1809⟩, step1810⟩, step1811⟩, step1812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1860 : Forces 13 101 6 [1,5,0,0,2,0,0,0,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step5065
  decide +kernel

theorem step1952 : Forces 13 101 6 [1,5,0,0,0,2,0,0,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step5198
  decide +kernel

theorem step604 : Forces 13 101 5 [1,4,0,0,0,2,0,0,0,0,0,3] [] Required := by
  refine advance 0 2 ?_ step1960
  decide +kernel

theorem step2007 : Forces 13 101 6 [1,5,0,0,0,2,0,0,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step5380
  decide +kernel

theorem step2099 : Forces 13 101 6 [1,5,0,0,0,0,2,0,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step5508
  decide +kernel

theorem step665 : Forces 13 101 5 [1,4,0,0,0,0,2,0,0,0,0,3] [] Required := by
  refine advance 0 2 ?_ step2107
  decide +kernel

theorem step2154 : Forces 13 101 6 [1,5,0,0,0,0,2,0,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step5690
  decide +kernel

theorem step2228 : Forces 13 101 6 [1,5,0,0,0,0,0,2,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step5817
  decide +kernel

theorem step2283 : Forces 13 101 6 [1,5,0,0,0,0,0,2,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step5975
  decide +kernel

theorem step775 : Forces 13 101 5 [1,0,0,0,0,0,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step2347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2348⟩, step2349⟩, step2350⟩, step2351⟩, step2352⟩, step2353⟩, step2354⟩, True.intro⟩, step2355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step785 : Forces 13 101 5 [1,0,0,0,0,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step2393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2394⟩, step2395⟩, step2396⟩, step2397⟩, step2398⟩, step2399⟩, step2400⟩, True.intro⟩, step2401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168 : Forces 13 101 4 [1,0,0,0,0,0,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step818⟩, step819⟩, step820⟩, step821⟩, step822⟩, step823⟩, step824⟩, step825⟩, True.intro⟩, step826⟩, True.intro⟩
  decide +kernel

theorem step2494 : Forces 13 101 6 [1,3,0,0,0,0,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step6417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6418⟩, step6419⟩, step6420⟩, step6421⟩, step6422⟩, step6423⟩, step6424⟩, step6425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171 : Forces 13 101 4 [1,0,3,0,0,0,0,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step829⟩, True.intro⟩, step830⟩, step831⟩, step832⟩, step833⟩, step834⟩, step835⟩, step836⟩, True.intro⟩, step837⟩
  decide +kernel

theorem step172 : Forces 13 101 4 [1,0,0,3,0,0,0,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step839⟩, step840⟩, True.intro⟩, step841⟩, step842⟩, step843⟩, step844⟩, step845⟩, step846⟩, True.intro⟩, step847⟩
  decide +kernel

theorem step173 : Forces 13 101 4 [1,0,0,0,3,0,0,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step849⟩, step850⟩, step851⟩, True.intro⟩, step852⟩, step853⟩, step854⟩, step855⟩, step856⟩, True.intro⟩, step857⟩
  decide +kernel

theorem step174 : Forces 13 101 4 [1,0,0,0,0,3,0,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step859⟩, step860⟩, step861⟩, step862⟩, True.intro⟩, step863⟩, step864⟩, step865⟩, step866⟩, True.intro⟩, step867⟩
  decide +kernel

theorem step175 : Forces 13 101 4 [1,0,0,0,0,0,3,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step869⟩, step870⟩, step871⟩, step872⟩, step873⟩, True.intro⟩, step874⟩, step875⟩, step876⟩, True.intro⟩, step877⟩
  decide +kernel

theorem step176 : Forces 13 101 4 [1,0,0,0,0,0,0,3,0,0,2,0] [] Required := by
  refine splitGap ?_ step878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step879⟩, step880⟩, step881⟩, step882⟩, step883⟩, step884⟩, True.intro⟩, step885⟩, step886⟩, True.intro⟩, step887⟩
  decide +kernel

theorem step177 : Forces 13 101 4 [1,0,0,0,0,0,0,0,3,0,2,0] [] Required := by
  refine splitGap ?_ step888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step889⟩, step890⟩, step891⟩, step892⟩, step893⟩, step894⟩, step895⟩, True.intro⟩, step896⟩, True.intro⟩, step897⟩
  decide +kernel

theorem step2781 : Forces 13 101 6 [1,0,0,4,0,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6715⟩, step6716⟩, True.intro⟩, step6717⟩, step6718⟩, step6719⟩, step6720⟩, step6721⟩, step6722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2782 : Forces 13 101 6 [1,0,0,0,4,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6724⟩, step6725⟩, step6726⟩, True.intro⟩, step6727⟩, step6728⟩, step6729⟩, step6730⟩, step6731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2783 : Forces 13 101 6 [1,0,0,0,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6733⟩, step6734⟩, step6735⟩, step6736⟩, True.intro⟩, step6737⟩, step6738⟩, step6739⟩, step6740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2784 : Forces 13 101 6 [1,0,0,0,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6742⟩, step6743⟩, step6744⟩, step6745⟩, step6746⟩, True.intro⟩, step6747⟩, step6748⟩, step6749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2785 : Forces 13 101 6 [1,0,0,0,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step6750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6751⟩, step6752⟩, step6753⟩, step6754⟩, step6755⟩, step6756⟩, True.intro⟩, step6757⟩, step6758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step906 : Forces 13 101 5 [1,0,0,0,0,0,0,0,4,0,2,3] [] Required := by
  refine advance 10 12 ?_ step2786
  decide +kernel

theorem step2789 : Forces 13 101 6 [1,3,0,5,0,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step6777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6778⟩, True.intro⟩, step6779⟩, step6780⟩, step6781⟩, step6782⟩, step6783⟩, step6784⟩, step6785⟩, True.intro⟩
  decide +kernel

theorem step2790 : Forces 13 101 6 [1,3,0,0,5,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step6786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6787⟩, step6788⟩, True.intro⟩, step6789⟩, step6790⟩, step6791⟩, step6792⟩, step6793⟩, step6794⟩, True.intro⟩
  decide +kernel

theorem step2792 : Forces 13 101 6 [1,3,0,0,0,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step6804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6805⟩, step6806⟩, step6807⟩, step6808⟩, True.intro⟩, step6809⟩, step6810⟩, step6811⟩, step6812⟩, True.intro⟩
  decide +kernel

theorem step2794 : Forces 13 101 6 [1,3,0,0,0,0,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step6822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6823⟩, step6824⟩, step6825⟩, step6826⟩, step6827⟩, step6828⟩, True.intro⟩, step6829⟩, step6830⟩, True.intro⟩
  decide +kernel

theorem step2796 : Forces 13 101 6 [1,3,0,0,0,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step6840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6841⟩, step6842⟩, step6843⟩, step6844⟩, step6845⟩, step6846⟩, step6847⟩, step6848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182 : Forces 13 101 4 [1,0,3,0,0,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step910⟩, True.intro⟩, step911⟩, step912⟩, step913⟩, step914⟩, step915⟩, step916⟩, step917⟩, step918⟩, True.intro⟩
  decide +kernel

theorem step183 : Forces 13 101 4 [1,0,0,3,0,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step920⟩, step921⟩, True.intro⟩, step922⟩, step923⟩, step924⟩, step925⟩, step926⟩, step927⟩, step928⟩, True.intro⟩
  decide +kernel

theorem step2915 : Forces 13 101 6 [1,4,0,0,3,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7286⟩, step7287⟩, True.intro⟩, step7288⟩, step7289⟩, step7290⟩, step7291⟩, step7292⟩, step7293⟩, True.intro⟩
  decide +kernel

theorem step933 : Forces 13 101 5 [1,0,0,0,3,4,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step2925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2926⟩, step2927⟩, step2928⟩, True.intro⟩, True.intro⟩, step2929⟩, step2930⟩, step2931⟩, step2932⟩, step2933⟩, True.intro⟩
  decide +kernel

theorem step934 : Forces 13 101 5 [1,0,0,0,3,0,4,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step2934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2935⟩, step2936⟩, step2937⟩, True.intro⟩, step2938⟩, True.intro⟩, step2939⟩, step2940⟩, step2941⟩, step2942⟩, True.intro⟩
  decide +kernel

theorem step2977 : Forces 13 101 6 [1,0,0,0,3,0,0,0,5,0,4,2] [] Required := by
  refine advance 10 12 ?_ step7527
  decide +kernel

theorem step2979 : Forces 13 101 6 [1,4,0,0,0,3,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7530⟩, step7531⟩, step7532⟩, True.intro⟩, step7533⟩, step7534⟩, step7535⟩, step7536⟩, step7537⟩, True.intro⟩
  decide +kernel

theorem step944 : Forces 13 101 5 [1,0,0,0,0,3,4,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step3007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3008⟩, step3009⟩, step3010⟩, step3011⟩, True.intro⟩, True.intro⟩, step3012⟩, step3013⟩, step3014⟩, step3015⟩, True.intro⟩
  decide +kernel

theorem step3049 : Forces 13 101 6 [1,0,0,0,0,3,0,5,0,0,4,2] [] Required := by
  refine advance 10 12 ?_ step7805
  decide +kernel

theorem step3050 : Forces 13 101 6 [1,0,0,0,0,3,0,0,5,0,4,2] [] Required := by
  refine advance 10 12 ?_ step7806
  decide +kernel

theorem step3052 : Forces 13 101 6 [1,4,0,0,0,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7809⟩, step7810⟩, step7811⟩, step7812⟩, True.intro⟩, step7813⟩, step7814⟩, step7815⟩, step7816⟩, True.intro⟩
  decide +kernel

theorem step952 : Forces 13 101 5 [1,0,0,4,0,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step3062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3063⟩, step3064⟩, True.intro⟩, step3065⟩, step3066⟩, True.intro⟩, step3067⟩, step3068⟩, step3069⟩, step3070⟩, True.intro⟩
  decide +kernel

theorem step954 : Forces 13 101 5 [1,0,0,0,0,4,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step3080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3081⟩, step3082⟩, step3083⟩, step3084⟩, True.intro⟩, True.intro⟩, step3085⟩, step3086⟩, step3087⟩, step3088⟩, True.intro⟩
  decide +kernel

theorem step955 : Forces 13 101 5 [1,0,0,0,0,0,3,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step3089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3090⟩, step3091⟩, step3092⟩, step3093⟩, step3094⟩, True.intro⟩, True.intro⟩, step3095⟩, step3096⟩, step3097⟩, True.intro⟩
  decide +kernel

theorem step3119 : Forces 13 101 6 [1,0,0,5,0,0,3,0,0,0,4,2] [] Required := by
  refine advance 10 12 ?_ step8081
  decide +kernel

theorem step3125 : Forces 13 101 6 [1,4,0,0,0,0,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step8087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8088⟩, step8089⟩, step8090⟩, step8091⟩, step8092⟩, True.intro⟩, step8093⟩, step8094⟩, step8095⟩, True.intro⟩
  decide +kernel

theorem step965 : Forces 13 101 5 [1,0,0,0,0,0,4,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step3162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3163⟩, step3164⟩, step3165⟩, step3166⟩, step3167⟩, True.intro⟩, True.intro⟩, step3168⟩, step3169⟩, step3170⟩, True.intro⟩
  decide +kernel

theorem step3183 : Forces 13 101 6 [1,0,0,5,0,0,0,3,0,0,4,2] [] Required := by
  refine advance 10 12 ?_ step8311
  decide +kernel

theorem step3189 : Forces 13 101 6 [1,4,0,0,0,0,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step8315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8316⟩, step8317⟩, step8318⟩, step8319⟩, step8320⟩, step8321⟩, True.intro⟩, step8322⟩, step8323⟩, True.intro⟩
  decide +kernel

theorem step3240 : Forces 13 101 6 [1,0,0,0,0,5,0,0,3,0,4,2] [] Required := by
  refine advance 10 12 ?_ step8484
  decide +kernel

theorem step189 : Forces 13 101 4 [1,0,0,0,0,0,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step980⟩, step981⟩, step982⟩, step983⟩, step984⟩, step985⟩, step986⟩, step987⟩, True.intro⟩, step988⟩, True.intro⟩
  decide +kernel

theorem step3309 : Forces 13 101 6 [1,0,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step8759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8760⟩, step8761⟩, True.intro⟩, step8762⟩, step8763⟩, step8764⟩, step8765⟩, step8766⟩, step8767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3310 : Forces 13 101 6 [1,0,0,0,4,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step8768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8769⟩, step8770⟩, step8771⟩, True.intro⟩, step8772⟩, step8773⟩, step8774⟩, step8775⟩, step8776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3311 : Forces 13 101 6 [1,0,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step8777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8778⟩, step8779⟩, step8780⟩, step8781⟩, True.intro⟩, step8782⟩, step8783⟩, step8784⟩, step8785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3312 : Forces 13 101 6 [1,0,0,0,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step8786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8787⟩, step8788⟩, step8789⟩, step8790⟩, step8791⟩, True.intro⟩, step8792⟩, step8793⟩, step8794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3313 : Forces 13 101 6 [1,0,0,0,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step8795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8796⟩, step8797⟩, step8798⟩, step8799⟩, step8800⟩, step8801⟩, True.intro⟩, step8802⟩, step8803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3314 : Forces 13 101 6 [1,0,0,0,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step8804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8805⟩, step8806⟩, step8807⟩, step8808⟩, step8809⟩, step8810⟩, step8811⟩, True.intro⟩, step8812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191 : Forces 13 101 4 [2,1,0,0,0,0,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1000⟩, step1001⟩, step1002⟩, step1003⟩, step1004⟩, step1005⟩, step1006⟩, step1007⟩, step1008⟩, step1009⟩
  decide +kernel

theorem step27 : Forces 13 101 3 [0,1,0,0,0,0,0,2,0,0,0,0] [] Required := by
  refine splitGap ?_ step225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step226⟩, True.intro⟩, step227⟩, step228⟩, step229⟩, step230⟩, step231⟩, True.intro⟩, step232⟩, step233⟩, step234⟩, step235⟩
  decide +kernel

theorem step1050 : Forces 13 101 5 [3,1,0,0,0,0,0,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step3428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3429⟩, step3430⟩, step3431⟩, step3432⟩, step3433⟩, step3434⟩, step3435⟩, step3436⟩, True.intro⟩, step3437⟩
  decide +kernel

theorem step3444 : Forces 13 101 6 [3,1,0,0,5,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step9157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9158⟩, step9159⟩, True.intro⟩, step9160⟩, step9161⟩, step9162⟩, step9163⟩, step9164⟩, step9165⟩, True.intro⟩
  decide +kernel

theorem step3450 : Forces 13 101 6 [3,1,0,0,0,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9212⟩, step9213⟩, step9214⟩, step9215⟩, step9216⟩, step9217⟩, step9218⟩, step9219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250 : Forces 13 101 4 [0,1,0,3,0,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step1062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step1063⟩, True.intro⟩, step1064⟩, True.intro⟩, step1065⟩, step1066⟩, step1067⟩, step1068⟩, step1069⟩, step1070⟩, step1071⟩, True.intro⟩
  decide +kernel

theorem step251 : Forces 13 101 4 [0,1,0,0,3,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step1072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step1073⟩, True.intro⟩, step1074⟩, step1075⟩, True.intro⟩, step1076⟩, step1077⟩, step1078⟩, step1079⟩, step1080⟩, step1081⟩, True.intro⟩
  decide +kernel

theorem step252 : Forces 13 101 4 [0,1,0,0,0,3,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step1082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step1083⟩, True.intro⟩, step1084⟩, step1085⟩, step1086⟩, True.intro⟩, step1087⟩, step1088⟩, step1089⟩, step1090⟩, step1091⟩, True.intro⟩
  decide +kernel

theorem step253 : Forces 13 101 4 [0,1,0,0,0,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step1092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step1093⟩, True.intro⟩, step1094⟩, step1095⟩, step1096⟩, step1097⟩, True.intro⟩, step1098⟩, step1099⟩, step1100⟩, step1101⟩, True.intro⟩
  decide +kernel

theorem step254 : Forces 13 101 4 [0,1,0,0,0,0,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step1102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step1103⟩, True.intro⟩, step1104⟩, step1105⟩, step1106⟩, step1107⟩, step1108⟩, True.intro⟩, step1109⟩, step1110⟩, step1111⟩, True.intro⟩
  decide +kernel

theorem step255 : Forces 13 101 4 [0,1,0,0,0,0,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step1112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step1113⟩, True.intro⟩, step1114⟩, step1115⟩, step1116⟩, step1117⟩, step1118⟩, step1119⟩, True.intro⟩, step1120⟩, step1121⟩, True.intro⟩
  decide +kernel

theorem step256 : Forces 13 101 4 [0,1,0,0,0,0,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step1122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step1123⟩, True.intro⟩, step1124⟩, step1125⟩, step1126⟩, step1127⟩, step1128⟩, step1129⟩, step1130⟩, True.intro⟩, step1131⟩, True.intro⟩
  decide +kernel

theorem step1137 : Forces 13 101 5 [0,1,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine advance 10 12 ?_ step3550
  decide +kernel

theorem step1138 : Forces 13 101 5 [0,1,0,0,0,0,4,0,0,0,3,2] [] Required := by
  refine advance 10 12 ?_ step3551
  decide +kernel

theorem step4 : Forces 13 101 2 [0,0,1,0,0,0,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step32 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step33⟩, step34⟩, True.intro⟩, step35⟩, step36⟩, step37⟩, step38⟩, step39⟩, step40⟩, step41⟩, step42⟩, step43⟩
  decide +kernel

theorem step290 : Forces 13 101 4 [2,0,0,1,0,0,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step1202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1203⟩, step1204⟩, True.intro⟩, step1205⟩, step1206⟩, step1207⟩, step1208⟩, step1209⟩, step1210⟩, step1211⟩, True.intro⟩
  decide +kernel

theorem step292 : Forces 13 101 4 [3,0,0,1,0,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step1212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1213⟩, step1214⟩, True.intro⟩, step1215⟩, step1216⟩, step1217⟩, step1218⟩, step1219⟩, step1220⟩, step1221⟩, True.intro⟩
  decide +kernel

theorem step312 : Forces 13 101 4 [2,0,0,0,1,0,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step1262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1263⟩, step1264⟩, step1265⟩, True.intro⟩, step1266⟩, step1267⟩, step1268⟩, step1269⟩, step1270⟩, step1271⟩, True.intro⟩
  decide +kernel

theorem step325 : Forces 13 101 4 [3,0,0,0,1,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step1292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1293⟩, step1294⟩, step1295⟩, True.intro⟩, step1296⟩, step1297⟩, step1298⟩, step1299⟩, step1300⟩, step1301⟩, True.intro⟩
  decide +kernel

theorem step345 : Forces 13 101 4 [2,0,0,0,0,1,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step1342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1343⟩, step1344⟩, step1345⟩, step1346⟩, True.intro⟩, step1347⟩, step1348⟩, step1349⟩, step1350⟩, step1351⟩, True.intro⟩
  decide +kernel

theorem step369 : Forces 13 101 4 [3,0,0,0,0,1,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step1392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1393⟩, step1394⟩, step1395⟩, step1396⟩, True.intro⟩, step1397⟩, step1398⟩, step1399⟩, step1400⟩, step1401⟩, True.intro⟩
  decide +kernel

end Pure13L101
